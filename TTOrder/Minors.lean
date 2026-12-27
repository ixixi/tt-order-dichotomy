module

public import TTOrder.Cuts

/-! Coordinates witnessing rank and invariance under an extension of fields. -/

@[expose] public section
namespace TTOrder

variable {K F m n : Type} [Field K] [Field F] [Fintype m] [Fintype n]

/-- Select a basis from the given rows, without taking linear combinations. -/
theorem row_basis (A : Matrix m n K) :
    ∃ f : Fin A.rank → m, Function.Injective f ∧
      Submodule.span K (Set.range (A.row ∘ f)) = Submodule.span K (Set.range A.row) ∧
      LinearIndependent K (A.row ∘ f) := by
  classical
  obtain ⟨ι, a, ha, hs, hi⟩ := exists_linearIndependent' K A.row
  let := Fintype.ofInjective a ha
  have h : A.rank = Fintype.card ι := by
    rw [← A.finrank_span_range_row, ← hs, finrank_span_eq_card hi]
  let e : Fin A.rank ≃ ι := Fintype.equivOfCardEq (by rw [Fintype.card_fin, h])
  exact ⟨a ∘ e, ha.comp e.injective, (congrArg (Submodule.span K)
    (e.surjective.range_comp (A.row ∘ a))).trans hs, hi.comp e e.injective⟩

/-- A square nonzero minor of size equal to the rank, including rank zero. -/
theorem rank_minor (A : Matrix m n K) :
    ∃ (f : Fin A.rank → m) (g : Fin A.rank → n), (A.submatrix f g).det ≠ 0 := by
  obtain ⟨f, _, _, hf⟩ := row_basis A
  let B := A.submatrix f id
  have hr : B.transpose.rank = A.rank := by
    rw [Matrix.rank_transpose, LinearIndependent.rank_matrix (M := B) hf, Fintype.card_fin]
  obtain ⟨g, _, _, hg⟩ := row_basis B.transpose
  let e := finCongr hr.symm
  refine ⟨f, g ∘ e, ?_⟩
  have h : LinearIndependent K (A.submatrix f (g ∘ e)).transpose.row :=
    hg.comp e e.injective
  rw [← Matrix.det_transpose]
  exact ((Matrix.isUnit_iff_isUnit_det _).mp (Matrix.linearIndependent_row_iff_isUnit.mp h)).ne_zero

theorem matrix_rank_map (A : Matrix m n K) (φ : K →+* F) : (A.map φ).rank = A.rank := by
  have transfer (k : ℕ) (f : Fin k → m) (g : Fin k → n) :
      ((A.map φ).submatrix f g).det ≠ 0 ↔ (A.submatrix f g).det ≠ 0 := by
    change (φ.mapMatrix (A.submatrix f g)).det ≠ 0 ↔ _
    rw [← φ.map_det, map_ne_zero_iff φ φ.injective]
  apply le_antisymm
  · obtain ⟨f, g, h⟩ := rank_minor (A.map φ)
    simpa [Matrix.rank_of_det_ne_zero ((transfer _ f g).mp h)] using A.rank_submatrix_le f g
  · obtain ⟨f, g, h⟩ := rank_minor A
    simpa [Matrix.rank_of_det_ne_zero ((transfer _ f g).mpr h)] using (A.map φ).rank_submatrix_le f g

variable {I : Type} {d : I → ℕ} [Fintype I] [DecidableEq I]

theorem cutRank_map (T : Tensor K d) (S : Finset I) (φ : K →+* F) :
    cutRank (fun x => φ (T x)) S = cutRank T S :=
  matrix_rank_map (flatten T S) φ

end TTOrder
