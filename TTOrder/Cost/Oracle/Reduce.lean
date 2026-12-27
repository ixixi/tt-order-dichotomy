module

public import TTOrder.Cost.Oracle.Lift

/-! Preserve the original labels when selecting linearly independent
rows. Every linear test which vanishes on the selected rows already
vanishes on all candidates. -/

@[expose] public section
namespace TTOrder.Oracle

variable {K X D : Type} [Field K] [Fintype X]

theorem reduce_exists (B : Finset ((X → K) × D)) :
    ∃ A ⊆ B, A.card ≤ Fintype.card X ∧ ∀ g : (X → K) →ₗ[K] K,
      (∀ a ∈ A, g a.1 = 0) → ∀ b ∈ B, g b.1 = 0 := by
  classical
  let M : Matrix (↥B) X K := Matrix.of fun b => b.val.1
  obtain ⟨f,_,hs,_⟩ := row_basis M
  let A := Finset.univ.image (fun i => (f i).val)
  refine ⟨A,?_,Finset.card_image_le.trans ?_,?_⟩
  · intro a ha
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp ha
    exact (f i).property
  · rw [Finset.card_univ,Fintype.card_fin]
    exact M.rank_le_card_width
  · intro g hg b hb
    have hz : Submodule.span K (Set.range M.row) ≤ LinearMap.ker g := by
      rw [← hs, Submodule.span_le, Set.range_subset_iff]
      intro i
      exact LinearMap.mem_ker.mpr (hg (f i).val (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩))
    exact LinearMap.mem_ker.mp (hz (Submodule.subset_span (show b.1 ∈ Set.range M.row from ⟨⟨b,hb⟩,rfl⟩)))

noncomputable def reduce (B : Finset ((X → K) × D)) := (reduce_exists B).choose

theorem reduce_subset (B : Finset ((X → K) × D)) : reduce B ⊆ B :=
  (reduce_exists B).choose_spec.1

theorem reduce_size (B : Finset ((X → K) × D)) : (reduce B).card ≤ Fintype.card X :=
  (reduce_exists B).choose_spec.2.1

theorem reduce_vanish (B : Finset ((X → K) × D)) (g : (X → K) →ₗ[K] K)
    (hg : ∀ a ∈ reduce B, g a.1 = 0) : ∀ b ∈ B, g b.1 = 0 :=
  (reduce_exists B).choose_spec.2.2 g hg

end TTOrder.Oracle
