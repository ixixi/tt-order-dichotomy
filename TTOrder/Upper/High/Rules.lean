module

public import TTOrder.Walk

/-! Abstract consequences of the crossing lemma for a high interval. -/

@[expose] public section
namespace TTOrder

/-- On the interval from J to G, every rank is at least three, and
the two union estimates hold for cuts of rank at most four. -/
structure HighRules {I : Type} [DecidableEq I] (r : Finset I → ℕ) (J G : Finset I) : Prop where
  lower : ∀ X, J ⊆ X → X ⊆ G → 3 ≤ r X
  step : ∀ X Y, (J ⊆ X ∧ X ⊆ G) → (J ⊆ Y ∧ Y ⊆ G) → r X ≤ 4 → r Y ≤ 4 →
    (r X = 3 → r (X ∪ Y) ≤ r Y ∧ (r (X ∪ Y) = r Y → r (X ∩ Y) = 3)) ∧
    (4 ≤ r (X ∩ Y) → r (X ∪ Y) ≤ 4)

end TTOrder
