module

public import TTOrder.Cost.FlatChars.Coeffs
public import TTOrder.Cost.FlatChars.Perm
public import TTOrder.Cost.FlatChars.Polynomial
public import Mathlib.FieldTheory.RatFunc.IntermediateField

/-! The rational-function extension used for generic ranks adds no
roots of the quadratic equations used to enumerate characters. -/

@[expose] public section
namespace TTOrder.FlatChars

theorem closed_ratFunc (K : Type) [Field K] : Closed (RatFunc.C : K →+* RatFunc K) := by
  intro c t h
  by_contra hn
  have ht : ¬∃ y : K, t = RatFunc.C y := fun ⟨y,hy⟩ => hn ⟨y,hy.symm⟩
  exact RatFunc.transcendental_of_ne_C t ht (algebraic (c := c) h)

end TTOrder.FlatChars
