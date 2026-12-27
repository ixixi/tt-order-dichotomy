module

public import TTOrder.Algebra.Product.Cube
public import TTOrder.Algebra.Extract

/-! Products of maximal implication blocks (§4). A rank witness in one
component gives a common pivot, the product formula, nontrivial coefficient
spaces and all the residuals used for open blocks. -/

@[expose] public section
namespace TTOrder

open Product Module

variable {I K : Type} [Fintype I] [DecidableEq I] [Field K] [Infinite K] {n : I → ℕ}
  {T : Tensor K n} {L R S : Finset I}

/-- Two maximal blocks already suffice for the dimension claim. A
nontrivial block cut cannot separate independent factors in one component.
All conclusions use the same pivot and product base point. -/
theorem product_residual (hl : L ⊆ S) (hr : Disjoint S R)
    (he : cutRank T S = partialRank T L R) (hg : cutRank T S ≤ 4)
    (single : ∀ i j, SameComponent T i j) (many : 2 ≤ (family T L R S).card) :
    ∃ p : Pivot T (outer T L R S) Sᶜ (cutRank T S),
      p.U.rank = cutRank T S ∧ p.W.rank = cutRank T S ∧
      (∀ xs : List (Finset I), xs.Nodup → xs.toFinset = family T L R S →
        ∀ z, p.A z = p.U * (xs.map (fun B => p.factor B z)).prod * p.W) ∧
      (∀ B ∈ family T L R S,
        p.factor B p.base = 1 ∧ p.V B = Submodule.span K (Set.range (p.coefficient B)) ∧
        1 ∈ p.V B ∧ 2 ≤ finrank K (p.V B)) ∧
      (∀ B ∈ family T L R S, ∀ E ∈ family T L R S, B ≠ E →
        ∀ X ∈ p.V B, ∀ Y ∈ p.V E, Commute X Y) ∧
      (∀ B ∈ family T L R S, ∀ Q ⊆ B,
        (p.opening B Q).rank = cutRank T (outer T L R S ∪ Q)) ∧
      (∀ B ∈ family T L R S, ∀ Y : Finset I, (B ∩ Y).Nonempty → ¬ B ⊆ Y →
        ∃ z w : Covectors K n, p.factor B (splice Y z w) - p.factor B (splice Y z p.base) *
          p.factor B (splice Y p.base w) ≠ 0) := by
  have hw : Witness T L R S := ⟨hl,hr,he,hg⟩
  obtain ⟨p⟩ := hw.pivot
  refine ⟨p,p.rank_U,p.rank_W,hw.representation p,?_,?_,?_,?_⟩
  · intro B hb
    have ht := hw.tight hb
    exact ⟨p.factor_base B,p.coefficient_span ht.left ht.right,p.identity_mem B,
      hw.dimension p single many hb⟩
  · intro B hb E hE hn
    exact p.commute_space (hw.tight hb) (hw.tight hE) (blocks_disjoint hb hE hn)
  · intro B hb Q hq
    exact p.opening_rank hw.bottom.2.2.le (cutRank_compl T S).le (hw.tight hb) hq
  · intro B hb Y hi hn
    exact p.residual hw.bottom.2.2.le (cutRank_compl T S).le (hw.tight hb) (hw.strict hb hi hn)

/-- The actual coefficient family meets the hypotheses of the uniform
extraction theorem. Distinct IDs may still carry identical spaces. -/
theorem product_extract (hw : Witness T L R S) (single : ∀ i j, SameComponent T i j)
    (many : 177 ≤ (family T L R S).card)
    (p : Pivot T (outer T L R S) Sᶜ (cutRank T S)) :
    ∃ J A, UniformFamily p.V (family T L R S) J A := by
  refine extract_177 p.V _ (by rw [Fintype.card_fin]; exact hw.good) many
    (fun B _ => p.identity_mem B) (fun _ hb => hw.dimension p single (by omega) hb) ?_
  intro B hb E hE hn
  exact p.commute_space (hw.tight hb) (hw.tight hE) (blocks_disjoint hb hE hn)

end TTOrder
