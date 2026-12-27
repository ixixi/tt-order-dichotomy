module

public import TTOrder.Upper.Crossing
public import TTOrder.Upper.High

/-! The high-interval algorithm on tensor cuts. -/

@[expose] public section
namespace TTOrder

variable {I K F : Type} [Fintype I] [LinearOrder I] [Field K] [Field F]
  {n : I → ℕ} {T : Tensor K n} {J G : Finset I}

theorem solve_high_tensor (φ : K →+* F) (h : 3 ≤ partialRank (fun a => φ (T a)) J Gᶜ) :
    (∀ w, (High.solver J G).run (cutRank T) = some w → Walk (cutRank T) 4 J G w) ∧
    ((High.solver J G).run (cutRank T) = none ↔ ¬ Reach (cutRank T) 4 J G) ∧
    (High.solver J G).tests (cutRank T) ≤ (G \ J).card ^ 4 + 1 :=
  solve_high (high_crossing_map φ h)

end TTOrder
