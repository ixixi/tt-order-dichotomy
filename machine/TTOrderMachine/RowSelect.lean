module

public import TTOrder.Cost.RawBasis.Select
public import TTOrderMachine.LocalTime.Read
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain

/-! Computing row generators by comparing consecutive prefix ranks. -/

@[expose] public section
namespace TTOrder.RawBasis

open Cslib.Encoding Turing.MultiTapeTM ComputableInPolyTime

variable {K X : Type} [Field K] {d : X ↪ List Bool} {e : K ↪ List Bool}

def RankTime (e : K ↪ List Bool) :=
  ComputableInPolyTime (fun t : List (List K) × ℕ => (matrix t.1 t.2).rank)
      (encProd (encList (encList e)) encUnary) encUnary

theorem select_time (hr : RankTime e) {A : X → List (List K)} {n : X → ℕ}
    (ha : ComputableInPolyTime A d (encList (encList e))) (hn : ComputableInPolyTime n d encUnary) :
    ComputableInPolyTime (fun x => select (A x) (n x)) d (encList (encList e)) := by
  unfold RankTime at hr
  have hp := fst d encUnary
  have hi := snd d encUnary
  have h₁ := hr.comp ((listTakeWithInput (ha.comp hp) hi).prod (hn.comp hp))
  have h₂ := hr.comp ((listTakeWithInput (ha.comp hp) (unary_succ.comp hi)).prod (hn.comp hp))
  have h := filterWithInput (test := fun x i => raises (A x) (n x) i)
    (range.comp ((length_list _).comp ha)) (unary_lt' h₁ h₂)
  exact mapWithInput (f := fun x i => (A x).getD i []) h (listGetDWithInput (ha.comp hp) hi [])

end TTOrder.RawBasis
