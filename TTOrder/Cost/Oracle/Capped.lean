module

public import TTOrder.Cost.Oracle.Grid
public import TTOrder.Upper.Implication

/-! Capped tests are invariant under further extension once enough
scalars are available. This is the interface used by the search. -/

@[expose] public section
namespace TTOrder

variable {I K F : Type} [Fintype I] [DecidableEq I] [Field K] [Field F] {n : I → ℕ}
  {b : ℕ}

theorem capTest_map (φ : K →+* F) (T : Tensor K n) {S : Finset K}
    (hs : b+1 < S.card) :
    capTest (partialRank (fun a => φ (T a))) b = capTest (partialRank T) b := by
  funext L R
  by_cases hd : Disjoint L R
  · have h (j : ℕ) (hj : j ≤ b+1) :=
      generic_threshold φ T hd (hj.trans_lt hs)
    unfold capTest
    apply le_antisymm
    · exact le_min ((h _ (min_le_right ..)).mp (min_le_left ..)) (min_le_right ..)
    · exact min_le_min_right _ (partialRank_map_le φ T hd)
  · simp [capTest,partialRank,hd]

theorem gain_over_grid [Infinite F] (φ : K →+* F) (T : Tensor K n)
    {S : Finset K} (hs : b+1 < S.card) :
    LocalGain (capRank (cutRank T) b) (capTest (partialRank T) b) := by
  rw [← capTest_map φ T hs]
  exact LocalGain.cap (gain_map φ T) b

theorem gain_four_over_grid {E : Type} [Field E] [Infinite F] (ψ : E →+* F) (φ : K →+* E)
    (T : Tensor K n) {S : Finset E} (hs : 5 < S.card) :
    LocalGain (capRank (cutRank T) 4) (capTest (partialRank (fun a => φ (T a))) 4) := by
  rw [← capTest_map ψ _ (show 4+1 < S.card from hs)]
  exact LocalGain.cap (gain_map (ψ.comp φ) T) 4

end TTOrder
