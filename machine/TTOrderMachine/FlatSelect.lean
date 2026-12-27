module

public import TTOrder.Cost.FlatSelect
public import TTOrderMachine.FlatAlgebra
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership

/-! The four slots have fixed depth. Comparing every admissible pair
preserves the first minimum and works on unbounded input lists. -/

@[expose] public section
namespace TTOrder.FlatSelect

open Queue (Word Batch)
open Prepare (Mat)
open Cslib.Encoding Turing.MultiTapeTM ComputableInPolyTime

abbrev word := encList encUnary
abbrev batch := encList word

variable {K X : Type} {j : ℕ} {d : X ↪ List Bool} {e : K ↪ List Bool}
  {x : X → Word → List (Mat K j)} {l g : X → Batch}

noncomputable abbrev encOutput (j : ℕ) (e : K ↪ List Bool) :=
  encProd batch (encProd (FlatAlgebra.enc j e) encUnary)

theorem slots_time (hl : ComputableInPolyTime l d batch) (t : ℕ) :
    ComputableInPolyTime (fun p => slots (l p) t) d (encList batch) := by
  induction t with
  | zero => exact const [[]]
  | succ t ih =>
    have hp := fst d word
    have hi := snd d word
    have hq := fst (encProd d word) batch
    have hs := snd (encProd d word) batch
    have h := flatMapWithInput (f := fun p i => (slots (l p) t).map (i :: ·)) hl
      (mapWithInput (f := fun (p : X × Word) g => p.2 :: g) (ih.comp hp)
        ((cons word).comp ((hi.comp hq).prod hs)))
    exact (listAppend batch).comp (ih.prod h)

theorem familySize_time : ComputableInPolyTime familySize encUnary encUnary := by
  have h : ComputableInPolyTime (fun x => x) encUnary encUnary := id'
  change ComputableInPolyTime (fun x => familySize x) encUnary encUnary
  simpa only [familySize,decide_eq_true_eq] using
    ite' (unary_le' h (const 2)) (const (15 : ℕ) (encOut := encUnary))
      (ite' (decide_eq' h (const 3)) (const 36)
        (ite' (decide_eq' h (const 4)) (const 78) (const 162)))

theorem winners_time {f : X → Batch → ℕ} {a : X → List Batch}
    (hf : ComputableInPolyTime (fun p : X × Batch => f p.1 p.2) (encProd d batch) encUnary)
    (ha : ComputableInPolyTime a d (encList batch)) :
    ComputableInPolyTime (fun p => winners (f p) (a p)) d (encList batch) := by
  have hp := fst d batch
  have hq := fst (encProd d batch) batch
  have hb := snd (encProd d batch) batch
  exact filterWithInput (test := fun p i => (a p).all fun b => decide (f p i ≤ f p b)) ha
    (allWithInput (test := fun (p : X × Batch) b => decide (f p.1 p.2 ≤ f p.1 b))
      (ha.comp hp) (unary_le' (hf.comp hq) (hf.comp ((hp.comp hq).prod hb))))

variable [Field K] [DecidableEq K]

def Fast (d : X ↪ List Bool) (x : X → Word → List (Mat K j)) (e : K ↪ List Bool) : Prop :=
  ComputableInPolyTime (fun p : X × Word => x p.1 p.2) (encProd d word) (FlatAlgebra.enc j e)

omit [Field K] [DecidableEq K] in
theorem Fast.pull {Y : Type} {c : Y ↪ List Bool} {a : Y → X} (hx : Fast d x e)
    (ha : ComputableInPolyTime a c d) : Fast c (fun y => x (a y)) e := by
  unfold Fast at hx
  exact hx.comp ((ha.comp (fst _ _)).prod (snd _ _))

theorem pool_time (op : FlatAlgebra.Fast j e) (hx : Fast d x e)
    (hl : ComputableInPolyTime l d batch) :
    ComputableInPolyTime (fun p => pool (x p) (l p)) d batch :=
  filterWithInput (test := fun p i => Prepare.central (x p i)) hl (op.central.comp hx)

theorem algebra_time (op : FlatAlgebra.Fast j e) (hx : Fast d x e)
    (hl : ComputableInPolyTime l d batch) (hg : ComputableInPolyTime g d batch) :
    ComputableInPolyTime (fun p => algebra (x p) (l p) (g p)) d (FlatAlgebra.enc j e) := by
  let : BEq Word := instBEqOfDecidableEq
  have h := filterWithInput (test := fun p i => decide (i ∈ g p)) hl
    (decide_mem (hg.comp (fst d word)) (snd d word))
  have hw := flatMapWithInput (encA := word) (f := x) h hx
  exact op.basis.comp hw

theorem covered_time (op : FlatAlgebra.Fast j e) (hx : Fast d x e)
    (hl : ComputableInPolyTime l d batch) (hg : ComputableInPolyTime g d batch) :
    ComputableInPolyTime (fun p => covered (x p) (l p) (g p)) d batch := by
  have h := algebra_time op hx hl hg
  unfold Fast at hx
  have hi := op.contains.comp ((h.comp (fst d word)).prod hx)
  exact filterWithInput (test := fun p i => FlatAlgebra.contains (algebra (x p) (l p) (g p)) (x p i))
    (pool_time op hx hl) hi

theorem dim_time (op : FlatAlgebra.Fast j e) (hx : Fast d x e)
    (hl : ComputableInPolyTime l d batch) (hg : ComputableInPolyTime g d batch) :
    ComputableInPolyTime (fun p => dim (x p) (l p) (g p)) d encUnary :=
  op.dimension.comp (algebra_time op hx hl hg)

theorem enough_time (op : FlatAlgebra.Fast j e) (hx : Fast d x e)
    (hl : ComputableInPolyTime l d batch) (hg : ComputableInPolyTime g d batch) :
    ComputableInPolyTime (fun p => enough (x p) (l p) (g p)) d encBool :=
  unary_le' (familySize_time.comp (dim_time op hx hl hg))
    ((length_list word).comp (covered_time op hx hl hg))

theorem best_time (op : FlatAlgebra.Fast j e) (hx : Fast d x e)
    (hl : ComputableInPolyTime l d batch) :
    ComputableInPolyTime (fun p => best (x p) (l p)) d batch := by
  have hp := fst d batch
  have hg := snd d batch
  have ht := enough_time op (hx.pull hp) (hl.comp hp) hg
  have hd := dim_time op (hx.pull hp) (hl.comp hp) hg
  have ho := filterWithInput (test := fun p => enough (x p) (l p))
    (slots_time (pool_time op hx hl) 4) ht
  have hw := winners_time (f := fun p => dim (x p) (l p)) hd ho
  simpa only [best,options,List.head?_eq_getElem?,List.getD_eq_getElem?_getD] using
    listGetDWithInput hw (const 0) []

theorem run_time (op : FlatAlgebra.Fast j e) (hx : Fast d x e)
    (hl : ComputableInPolyTime l d batch) :
    ComputableInPolyTime (fun p => run (x p) (l p)) d (encOutput j e) := by
  have hg := best_time op hx hl
  have ha := algebra_time op hx hl hg
  have hd := dim_time op hx hl hg
  exact (listTakeWithInput (covered_time op hx hl hg) (familySize_time.comp hd)).prod (ha.prod hd)

end TTOrder.FlatSelect
