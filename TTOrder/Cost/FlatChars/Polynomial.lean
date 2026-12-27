module

public import TTOrder.Cost.Characters.Chart
public import Mathlib.RingTheory.Algebraic.Defs

/-! Every root tested by the character procedure is algebraic, also
in characteristic two. -/

@[expose] public section
namespace TTOrder.FlatChars

open Polynomial
variable {K F : Type} [Field K] [Field F] [Algebra K F]

theorem algebraic {c : K × K} {x : F}
    (h : Characters.IsRoot (algebraMap K F c.1,algebraMap K F c.2) x) :
    IsAlgebraic K x := by
  refine ⟨X^2 - (C c.1 + C c.2 * X),?_,?_⟩
  · intro he
    have ht := congrArg (fun p : K[X] => p.coeff 2) he
    simp at ht
  · rw [map_sub,map_pow,aeval_X,map_add,aeval_C,map_mul,aeval_C,aeval_X,pow_two,sub_eq_zero]
    exact h

end TTOrder.FlatChars
