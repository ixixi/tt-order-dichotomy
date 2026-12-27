module

public import TTOrderMachine.Basis.Scan
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Finite
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
public import TTOrder.Cost.Encoding.Scalars
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain

/-! Internally each field element has a fixed-length code. A pivot
keeps every row length unchanged, so a step can only enlarge the
framed unary counter, by at most two bits. -/

@[expose] public section
namespace TTOrder.RawBasis

open Cslib.Encoding Turing.MultiTapeTM ComputableInPolyTime

noncomputable def sym (K : Type) [Fintype K] [DecidableEq K] : K ↪ List Bool :=
  let c := Encoding.fixed (Finset.univ : Finset K).toList (fun _ => by simp)
  ⟨c.put,c.injective⟩

noncomputable abbrev encState (K : Type) [Fintype K] [DecidableEq K] : State K ↪ List Bool :=
  encProd encUnary (encList (encList (sym K)))

variable {K X : Type} [Field K] [Fintype K] [DecidableEq K]
  {d : X ↪ List Bool} {i : X → ℕ} {u v : X → List K}

omit [Field K] in
private theorem sym_length (x : K) : (sym K x).length = Fintype.card K := by
  change (Encoding.fixedWord Finset.univ.toList x).length = _
  simp [Encoding.fixedWord]

private theorem cancel_bits (i : ℕ) (u v : List K) :
    (encList (sym K) (cancel i u v)).length = (encList (sym K) v).length := by
  simp only [Cslib.Encoding.length_encList,sym_length,List.map_const',cancel_length]

private theorem cancel_rows (i : ℕ) (u : List K) (A : List (List K)) :
    (encList (encList (sym K)) (A.map (cancel i u))).length =
      (encList (encList (sym K)) A).length := by
  simp only [Cslib.Encoding.length_encList (encList _),List.map_map,List.length_map,
    Function.comp_def,cancel_bits]

theorem pivotStep_growth (t : State K) (i : ℕ) :
    (encState K (pivotStep t i)).length ≤ (encState K t).length + 2 := by
  unfold pivotStep
  dsimp only
  split
  · exact Nat.le_add_right _ _
  · simp only [encState,length_encProd,encUnary_apply,List.length_replicate,cancel_rows]
    omega

private theorem pivot_time {A : X → List (List K)}
    (hi : ComputableInPolyTime i d encUnary)
    (hA : ComputableInPolyTime A d (encList (encList (sym K)))) :
    ComputableInPolyTime (fun x => pivot (i x) (A x)) d (encList (sym K)) := by
  have hp := fst d (encList (sym K))
  have hv := snd d (encList (sym K))
  have hget := listGetDWithInput hv (hi.comp hp) 0
  have hf := filterWithInput (test := fun x y => !(decide (y.getD (i x) 0 = 0))) hA
    (bool_not.comp (decide_eq' hget (const 0)))
  exact listGetDWithInput hf (const 0) []

private theorem cancel_time (hi : ComputableInPolyTime i d encUnary)
    (hu : ComputableInPolyTime u d (encList (sym K)))
    (hv : ComputableInPolyTime v d (encList (sym K))) :
    ComputableInPolyTime (fun x => cancel (i x) (u x) (v x)) d (encList (sym K)) := by
  have hp := fst d encUnary
  have hk := snd d encUnary
  have ha := listGetDWithInput (hv.comp hp) hk 0
  have hb := (listGetDWithInput hv hi 0).comp hp
  have hc := (listGetDWithInput hu hi 0).comp hp
  have hz := listGetDWithInput (hu.comp hp) hk 0
  let e := sym K
  have hw : ComputableInPolyTime (fun t : K × K × K × K =>
        t.1 - (t.2.1 / t.2.2.1) * t.2.2.2)
      (encProd e (encProd e (encProd e e))) e := of_finite _
  exact listTabulate (g := fun x k =>
      (v x).getD k 0 - ((v x).getD (i x) 0 / (u x).getD (i x) 0) * (u x).getD k 0)
    ((length_list e).comp hv) (hw.comp (ha.prod (hb.prod (hc.prod hz))))

theorem pivotStep_time (K : Type) [Field K] [Fintype K] [DecidableEq K] :
    ComputableInPolyTime (fun p : State K × ℕ => pivotStep p.1 p.2)
      (encProd (encState K) encUnary) (encState K) := by
  let d := encProd (encState K) encUnary
  have ht := fst (encState K) encUnary
  have hA := snd' ht
  have hi := snd (encState K) encUnary
  have hu := pivot_time hi hA
  have hp := fst d (encList (sym K))
  have hv := snd d (encList (sym K))
  have htest := decide_eq' (listGetDWithInput hu hi 0) (const 0)
  have hrows := mapWithInput
    (f := fun (p : State K × ℕ) y => cancel p.2 (pivot p.2 p.1.2) y) hA
    (cancel_time (hi.comp hp) (hu.comp hp) hv)
  exact ite' htest ht ((unary_succ.comp (fst' ht)).prod hrows)

private theorem resize_time {n : X → ℕ} (hn : ComputableInPolyTime n d encUnary)
    (hv : ComputableInPolyTime v d (encList (encFinite K))) :
    ComputableInPolyTime (fun x => resize (n x) (v x)) d (encList (sym K)) := by
  have ht : ComputableInPolyTime (fun a : K => a) (encFinite K) (sym K) := of_finite _
  exact listTabulate (g := fun x j => (v x).getD j 0) hn
    (ht.comp (listGetDWithInput (hv.comp (fst d encUnary)) (snd d encUnary) 0))

theorem finite_rank_time (K : Type) [Field K] [Fintype K] [DecidableEq K] :
    ComputableInPolyTime (fun t : List (List K) × ℕ => (matrix t.1 t.2).rank)
      (encProd (encList (encList (encFinite K))) encUnary) encUnary := by
  let a := encList (encFinite K)
  let d := encProd (encList a) encUnary
  have hA := fst (encList a) encUnary
  have hn := snd (encList a) encUnary
  have hstart : ComputableInPolyTime
      (fun t : List (List K) × ℕ => (0,t.1.map (resize t.2))) d (encState K) :=
    (const 0).prod (mapWithInput (f := fun (t : List (List K) × ℕ) => resize t.2) hA
      (resize_time (hn.comp (fst d a)) (snd d a)))
  have hrun := foldl_of_bounded_growth (step := pivotStep) (encA := encUnary)
    (growth := 2) (range.comp hn) hstart (pivotStep_time K) pivotStep_growth
  have he : (fun t : List (List K) × ℕ => (matrix t.1 t.2).rank) =
      (fun t => ((List.range t.2).foldl pivotStep (0,t.1.map (resize t.2))).1) :=
    funext fun _ => (rank_scan _ _).symm
  rw [he]
  exact fst' hrun

end TTOrder.RawBasis
