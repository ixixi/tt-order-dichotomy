module

public import TTOrder.Cost.FlatPoint
public import TTOrderMachine.LocalTime.Read
import TTOrderMachine.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain

/-! Each right-to-left step computes all the entries of one vector.
Bounding its retained bit length also bounds storage over data that do
not come from a train or whose purported input length is incorrect. -/

@[expose] public section
namespace TTOrder.FlatPoint

open Encoding Cslib.Encoding Turing.MultiTapeTM ComputableInPolyTime

variable {K X : Type} {d : X ↪ Bits} {e : K ↪ Bits}

abbrev encSlice (e : K ↪ Bits) := encProd (Flat.encBlock e) encUnary

def budget (m N : ℕ) := 2*(N*m)+N

def clip (e : K ↪ Bits) (m N : ℕ) (v : List K) : List K :=
  if decide ((encList e v).length ≤ budget m N) then v else []

theorem clip_eq {m N : ℕ} {v : List K} (hv : v.length ≤ N)
    (hw : ∀ a ∈ v, (e a).length ≤ m) : clip e m N v = v := by
  have h : (encList e v).length ≤ budget m N :=
    (Fixed.list_length_bound e v m hw).trans
      (Nat.add_le_add (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right m hv)) hv)
  simp only [clip,decide_eq_true h,ite_true]

theorem clip_bound (e : K ↪ Bits) (m N : ℕ) (v : List K) :
    (encList e (clip e m N v)).length ≤ budget m N := by
  unfold clip
  split
  · exact of_decide_eq_true ‹_›
  · simp

variable {b : ℕ → ℕ}

theorem budget_time (hb : ComputableInPolyTime b encUnary encUnary) :
    ComputableInPolyTime (fun N => budget (b N) N) encUnary encUnary :=
  unary_add' (unary_mul' (const 2) (unary_mul' id' hb)) id'

theorem clip_time (hb : ComputableInPolyTime b encUnary encUnary) {n : X → ℕ} {v : X → List K}
    (hn : ComputableInPolyTime n d encUnary) (hv : ComputableInPolyTime v d (encList e)) :
    ComputableInPolyTime (fun x => clip e (b (n x)) (n x) (v x)) d (encList e) := by
  have hw : ComputableInPolyTime (fun u => encList e u) (encList e) encBits := of_eq fun _ => rfl
  have hl := length_bits.comp (hw.comp hv)
  exact ite' (unary_le' hl ((budget_time hb).comp hn)) hv (const [])

variable [Field K] {t : X → Slice K} {v : X → List K}

theorem cell_time (op : Local.Operations e) {i : X → ℕ}
    (ht : ComputableInPolyTime t d (encSlice e)) (hv : ComputableInPolyTime v d (encList e))
    (hi : ComputableInPolyTime i d encUnary) :
    ComputableInPolyTime (fun p => cell (t p) (v p) (i p)) d e := by
  have hp := fst d encUnary
  have hk := snd d encUnary
  have hg := Local.coreAt_time ((fst' ht).comp hp) ((snd' ht).comp hp) (hi.comp hp) hk
  have hx := listGetDWithInput (hv.comp hp) hk 0
  have hq := fst' (snd' (snd' (fst' ht)))
  have hm := mapWithInput
    (f := fun p k => Local.coreAt (t p).1 (t p).2 (i p) k * (v p).getD k 0)
    (range.comp hq) (op.mul.comp (hg.prod hx))
  exact op.sum.comp hm

theorem act_time (op : Local.Operations e)
    (ht : ComputableInPolyTime t d (encSlice e)) (hv : ComputableInPolyTime v d (encList e)) :
    ComputableInPolyTime (fun p => act (t p) (v p)) d (encList e) := by
  have hp := fst d encUnary
  exact listTabulate (g := fun p => cell (t p) (v p)) (fst' (snd' (fst' ht)))
    (cell_time op (ht.comp hp) (hv.comp hp) (snd d encUnary))

theorem sweep_time (op : Local.Operations e) (hb : ComputableInPolyTime b encUnary encUnary)
    {n : X → ℕ} {u : X → Flat.Data K} {x : X → List ℕ}
    (hn : ComputableInPolyTime n d encUnary) (hu : ComputableInPolyTime u d (Flat.encData e))
    (hx : ComputableInPolyTime x d (encList encUnary)) :
    ComputableInPolyTime (fun p => sweep (clip e (b (n p)) (n p)) (u p) (x p)) d (encList e) := by
  let f (N : ℕ) (w : List K) (a : Slice K) := clip e (b N) N (act a w)
  let henc := encProd encUnary (encList e)
  have hp := fst henc (encSlice e)
  have ht := snd henc (encSlice e)
  have hf := clip_time hb (fst' hp) (act_time op ht (snd' hp))
  have hl := (zip (Flat.encBlock e) encUnary).comp (hu.prod hx)
  have hrev := (listReverse (encSlice e)).comp hl
  have hsize := ((budget_time hb).comp hn).polyBounded
  have hfold := foldlWith_of_bounded_growth (encA := encSlice e) (step := f)
    hn hrev (const [1]) hf hsize
    (fun p w a _ => (clip_bound e (b (n p)) (n p) (act a w)).trans (Nat.le_add_left _ _))
  simp only [sweep,List.foldr_eq_foldl_reverse]
  exact hfold

theorem value_time (op : Local.Operations e) (hb : ComputableInPolyTime b encUnary encUnary) :
    ComputableInPolyTime (fun p : ℕ × Flat.Data K × List ℕ =>
      value (clip e (b p.1) p.1) p.2.1 p.2.2)
      (encProd encUnary (encProd (Flat.encData e) (encList encUnary))) e := by
  let henc := encProd (Flat.encData e) (encList encUnary)
  have hp := snd encUnary henc
  have h := sweep_time op hb (fst encUnary henc) (fst' hp) (snd' hp)
  exact listGetDWithInput h (const 0) 0

end TTOrder.FlatPoint
