module

public import TTOrder.Upper.Deletion
public import TTOrder.Upper.Grid

/-! Witnesses and implication blocks for the tensor itself. Over a finite
input field we perform the tests in an infinite extension. -/

@[expose] public section
namespace TTOrder

variable {I K F : Type} [Fintype I] [DecidableEq I] [Field K] [Field F] [Infinite F]
  {n : I → ℕ} {T : Tensor K n} {J H L R S : Finset I} {i : I}

theorem gain_map (φ : K →+* F) (T : Tensor K n) :
    LocalGain (cutRank T) (partialRank (fun a => φ (T a))) := by
  have h : LocalGain (cutRank (fun a => φ (T a))) (partialRank (fun a => φ (T a))) :=
    gain_local _
  rwa [show cutRank (fun a => φ (T a)) = cutRank T from funext (fun S => cutRank_map T S φ)] at h

theorem witness_four (φ : K →+* F) (ht : T ≠ 0) (hj : J ⊆ S)
    (hh : Disjoint S H) (hgood : cutRank T S ≤ 4) :
    ∃ L R, J ⊆ L ∧ H ⊆ R ∧ L ⊆ S ∧ Disjoint S R ∧
      partialRank (fun a => φ (T a)) L R = cutRank T S ∧
      L.card ≤ J.card + 3 ∧ R.card ≤ H.card + 3 :=
  small_witness_map φ ht (LocalGain.cap (gain_map φ T) 4) hj hh hgood

theorem tensor_follows_iff (φ : K →+* F) (T : Tensor K n)
    (hk : partialRank (fun a => φ (T a)) L R ≤ 4) :
    Follows (capTest (partialRank (fun a => φ (T a))) 4) L R S ↔
      L ⊆ S ∧ Disjoint S R ∧ cutRank T S = partialRank (fun a => φ (T a)) L R := by
  rw [follows_iff (SoundTests.cap (partialRank_sound_map φ T) 4) (LocalGain.cap (gain_map φ T) 4),
    capped_equality hk]

omit [Fintype I] in
theorem eraseBlocks_subset (h : Test I) (L R S : Finset I) (D : Set I) :
    eraseBlocks h L R S D ⊆ S := by
  classical
  exact Finset.filter_subset _ _

theorem tensor_cube (φ : K →+* F) (hl : L ⊆ S) (hr : Disjoint S R)
    (he : cutRank T S = partialRank (fun a => φ (T a)) L R)
    (hgood : cutRank T S ≤ 4) (D : Set I)
    (hD : ∀ j ∈ D, MaximalBlock (capTest (partialRank (fun a => φ (T a))) 4) L R S j) :
    let Y := eraseBlocks (capTest (partialRank (fun a => φ (T a))) 4) L R S D
    L ⊆ Y ∧ Disjoint Y R ∧ cutRank T Y = cutRank T S ∧
      ∀ P ⊆ S, cutRank T (P ∩ Y) ≤ cutRank T P := by
  classical
  intro Y
  obtain ⟨h1,h2,h3⟩ := implication_cube_four (partialRank_sound_map φ T)
    (LocalGain.cap (gain_map φ T) 4) hl hr he hgood D hD
  have hy : Y ⊆ S := eraseBlocks_subset _ _ _ _ _
  exact ⟨h1,h2,h3,fun P hp => project_rank_map φ hy hp
    (witness_projection φ hy h1 hr (h3.trans he))⟩

theorem singleton_reach (φ : K →+* F) (hj : J ⊆ L) (hl : L ⊆ S) (hr : Disjoint S R)
    (he : cutRank T S = partialRank (fun a => φ (T a)) L R)
    (hgood : cutRank T S ≤ 4)
    (hm : MaximalBlock (capTest (partialRank (fun a => φ (T a))) 4) L R S i)
    (hs : ∀ j, Block (capTest (partialRank (fun a => φ (T a))) 4) L R j i → j = i) :
    J ⊆ S.erase i ∧ cutRank T (S.erase i) = cutRank T S ∧
      (Reach (cutRank T) 4 J S ↔ Reach (cutRank T) 4 J (S.erase i)) :=
  delete_singleton φ (LocalGain.cap (gain_map φ T) 4) hj hl hr he hgood hm hs

end TTOrder
