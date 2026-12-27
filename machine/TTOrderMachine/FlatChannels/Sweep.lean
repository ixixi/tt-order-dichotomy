module

public import TTOrderMachine.FlatChannels.Update
public import TTOrderMachine.FlatSolve
public import TTOrderMachine.Characters.Matrix
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain

/-! A size-guarded sweep and a fixed-order normalization by Cramer's rule. -/

@[expose] public section
namespace TTOrder.FlatChannels

open Cslib.Encoding Turing.MultiTapeTM ComputableInPolyTime Local RawBasis Characters

variable {K X : Type} {j : ℕ} {d : X ↪ List Bool} {e : K ↪ List Bool}

private theorem frame_time {r q : X → ℕ}
    (hr : ComputableInPolyTime r d encUnary) (hq : ComputableInPolyTime q d encUnary) :
    ComputableInPolyTime (fun x => framed (r x) (q x)) d encUnary :=
  unary_add' (unary_mul' (const 2) (unary_mul' hr hq)) hr

private theorem allowance_time (j : ℕ) {q : ℕ → ℕ} (hq : ComputableInPolyTime q encUnary encUnary) :
    ComputableInPolyTime (fun n => budget 1 (q n) (j*j*n)) encUnary encUnary := by
  have hm := (maxRank_time 1).comp (unary_mul' (const (j*j)) (id' (encIn := encUnary)))
  exact frame_time hm (frame_time hm hq)

private theorem guard_time (j : ℕ) {q : ℕ → ℕ} (hq : ComputableInPolyTime q encUnary encUnary)
    {n : X → ℕ} {A : X → Rows K} (hn : ComputableInPolyTime n d encUnary)
    (ha : ComputableInPolyTime A d (encRows e)) :
    ComputableInPolyTime (fun x => clip e 1 (q (n x)) (j*j*n x) (A x)) d (encRows e) := by
  have hw : ComputableInPolyTime (fun B => encRows e B) (encRows e) encBits := of_eq fun _ => rfl
  have hl := length_bits.comp (hw.comp ha)
  exact ite' (unary_le' hl ((allowance_time j hq).comp hn)) ha (const [])

variable [Field K]

theorem sweep_time (j : ℕ) (op : Operations e) (hr : RankTime e)
    {q : ℕ → ℕ} (hq : ComputableInPolyTime q encUnary encUnary) {n : X → ℕ} {l : X → List (Layer K)}
    (hn : ComputableInPolyTime n d encUnary) (hl : ComputableInPolyTime l d (encList (encLayer e))) :
    ComputableInPolyTime (fun p => sweep j (clip e 1 (q (n p)) (j*j*n p)) (l p)) d (encRows e) := by
  let f (a : ℕ) (A : Rows K) (t : Layer K) := clip e 1 (q a) (j*j*a) (step j t A)
  let henc := encProd encUnary (encRows e)
  have hp := fst henc (encLayer e)
  have ht := snd henc (encLayer e)
  have hstep := step_time j op hr ht (snd' hp)
  have hf := guard_time j hq (fst' hp) hstep
  have hrev := (listReverse (encLayer e)).comp hl
  have hsize := ((allowance_time j hq).comp hn).polyBounded
  have hfold := foldlWith_of_bounded_growth (encA := encLayer e) (step := f)
    hn hrev (const [(keys j 1).map fun _ => (1 : K)]) hf hsize
    (fun p A t _ => (clip_bound e 1 (q (n p)) (j*j*n p) (step j t A)).trans
      (Nat.le_add_left _ _))
  simp only [sweep,List.foldr_eq_foldl_reverse]
  exact hfold

variable {n : X → ℕ} {u : X → Flat.Data K} {l r b : X → List ℕ} {z : X → FlatPivot.Raw K}

theorem rows_time (j : ℕ) (op : Operations e) (hrank : RankTime e)
    {q : ℕ → ℕ} (hq : ComputableInPolyTime q encUnary encUnary) (hn : ComputableInPolyTime n d encUnary)
    (hu : ComputableInPolyTime u d (Flat.encData e)) (hl : ComputableInPolyTime l d (encList encUnary))
    (hr : ComputableInPolyTime r d (encList encUnary)) (hb : ComputableInPolyTime b d (encList encUnary))
    (hz : ComputableInPolyTime z d (FlatPivot.encRaw e)) :
    ComputableInPolyTime (fun p => rows j (clip e 1 (q (n p)) (j*j*n p))
      (u p) (l p) (r p) (b p) (z p)) d (encRows e) :=
  select_time hrank (sweep_time j op hrank hq hn (layers_time hu hl hr hb hz))
    (const (keys j 1).length)

theorem unpack_time (j : ℕ) {v : X → List K} (hv : ComputableInPolyTime v d (encList e)) :
    ComputableInPolyTime (fun p => Prepare.unpack (state j 1 (v p))) d (encMat j e) := by
  refine mat_time ?_
  intro a b
  exact listGetDWithInput hv (const (locate (keys j 1) ((a.val,b.val),0))) 0

theorem normalized_time (j : ℕ) (op : Arithmetic e) {M : X → Prepare.Mat K j} {v : X → List K}
    (hm : ComputableInPolyTime M d (encMat j e)) (hv : ComputableInPolyTime v d (encList e)) :
    ComputableInPolyTime (fun p => Prepare.normalized (M p) (state j 1 (v p))) d (encMat j e) := by
  refine mat_time ?_
  intro a b
  have ht := FlatSolve.quotient_time op.toOperations op.div
    (M := fun p => (M p).transpose) (x := fun p => Prepare.unpack (state j 1 (v p)) a)
    (fun i l => entry_time (M := M) hm (const l) (const i))
    (fun i => entry_time (unpack_time j hv) (const a) (const i)) b
  simpa only [Prepare.normalized,Matrix.of_apply,Recover.store_mem _ _ _ a (List.mem_finRange a),
    Recover.store_mem _ _ _ b (List.mem_finRange b)] using ht

theorem coefficients_time (j : ℕ) (op : Arithmetic e) (hrank : RankTime e)
    {q : ℕ → ℕ} (hq : ComputableInPolyTime q encUnary encUnary) (hn : ComputableInPolyTime n d encUnary)
    (hu : ComputableInPolyTime u d (Flat.encData e)) (hl : ComputableInPolyTime l d (encList encUnary))
    (hr : ComputableInPolyTime r d (encList encUnary)) (hb : ComputableInPolyTime b d (encList encUnary))
    (hz : ComputableInPolyTime z d (FlatPivot.encRaw e)) :
    ComputableInPolyTime (fun p => coefficients j (clip e 1 (q (n p)) (j*j*n p))
      (u p) (l p) (r p) (b p) (z p)) d (encList (encMat j e)) := by
  have ha := rows_time j op.toOperations hrank hq hn hu hl hr hb hz
  have h0 := rows_time j op.toOperations hrank hq hn hu hl hr (const []) hz
  have hm := unpack_time j (listGetDWithInput h0 (const 0) [])
  exact mapWithInput
    (f := fun p v => Prepare.normalized (minor j (clip e 1 (q (n p)) (j*j*n p))
      (u p) (l p) (r p) (z p)) (state j 1 v)) ha
    (normalized_time j op (hm.comp (fst d (encList e))) (snd d (encList e)))

end TTOrder.FlatChannels
