module

public import TTOrder.Cost.FlatRealize
public import TTOrderMachine.FlatRealize.Action
public import TTOrderMachine.ScanTime.Guard
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain

/-! Endpoints are obtained by fixed-depth coordinate tests. The matrix
and both input lists are allowed to be malformed. -/

@[expose] public section
namespace TTOrder.FlatRealize

open Cslib.Encoding Turing.MultiTapeTM ComputableInPolyTime
open Prepare (Mat)
open Characters (Arithmetic encMat entry_time)
open RawBasis (encRows)

variable {K X : Type} [Field K] [DecidableEq K] {j r : ℕ}
  {d : X ↪ List Bool} {e : K ↪ List Bool}
  {M : X → Mat K j} {xs : X → List (Mat K j)} {cs : X → List K}

omit [DecidableEq K] in
theorem encode_time {H : X → Mat K j →ₗ[K] Mat K 3}
    (h : ∀ i : Fin (j*j), ComputableInPolyTime (fun p => H p (unit i)) d (encMat 3 e)) :
    ComputableInPolyTime (fun p => encode (H p)) d (encRows e) := by
  exact mapConst (List.finRange (j*j))
    (f := fun p i => (List.finRange (3*3)).map fun k =>
      H p (unit i) (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2)
    (fun i _ => mapConst (List.finRange (3*3))
      (f := fun p k => H p (unit i) (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2)
      (fun k _ => entry_time (h i) (const (finProdFinEquiv.symm k).1)
        (const (finProdFinEquiv.symm k).2)))

theorem choose_time (op : Arithmetic e) (hx : ComputableInPolyTime xs d (encList (encMat j e)))
    {f : X → Chart j r → FlatAux.Output K}
    (hf : ∀ a, ComputableInPolyTime (fun p => f p a) d (encRows e)) (l : List (Chart j r)) :
    ComputableInPolyTime (fun p => choose (basisAt (xs p)) (f p) l) d (encRows e) := by
  induction l with
  | nil => exact const []
  | cons a l ih =>
    have ht := decide_eq' (det_time op (table_time a hx)) (const 0)
    simpa only [choose,decide_eq_true_eq] using ite' ht ih (hf a)

theorem regular3_time (op : Arithmetic e) (hm : ComputableInPolyTime M d (encMat j e))
    (hx : ComputableInPolyTime xs d (encList (encMat j e))) :
    ComputableInPolyTime (fun p => regular3 j (M p) (xs p)) d (encRows e) := by
  refine choose_time op hx (f := fun p a => encode (action a (basisAt (xs p)) (M p))) ?_ (charts j 3)
  intro a
  exact encode_time (H := fun p => action a (basisAt (xs p)) (M p))
    (fun i => action_time op a hx hm (const (unit i)))

theorem plus2_time (op : Arithmetic e) (hm : ComputableInPolyTime M d (encMat j e))
    (hx : ComputableInPolyTime xs d (encList (encMat j e)))
    (hc : ComputableInPolyTime cs d (encList e)) :
    ComputableInPolyTime (fun p => plus2 j (M p) (xs p) (cs p)) d (encRows e) := by
  refine choose_time op hx (f := fun p a =>
    encode (plus a (basisAt (xs p)) (M p) (fun i => (cs p).getD i.val 0))) ?_ (charts j 2)
  intro a
  exact encode_time (H := fun p => plus a (basisAt (xs p)) (M p) (fun i => (cs p).getD i.val 0))
    (fun i => plus_time op a hx hm (const (unit i)) hc)

end TTOrder.FlatRealize
