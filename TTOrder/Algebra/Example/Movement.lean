module

public import TTOrder.Algebra.Example.Rank

/-! Fixed dual cuts transpose the complementary regular cuts. Adding the
third label f on one side repeats certain columns or rows of those cuts. -/

@[expose] public section
namespace TTOrder.SwitchExample

open Matrix

theorem mix_flip (s a b : Word) : mix (flip s) a b = mix s b a := by
  rcases s with ⟨_ | _, _ | _, _ | _, _ | _⟩ <;> rfl

@[simp] theorem flip_flip (s : Word) : flip (flip s) = s := by
  simp [flip]

variable (K : Type) [Field K]

noncomputable def dualGrid (s : Word) := Matrix.of fun i j : Index =>
  dual K (coeff K (mix s i.1 j.1)) i.2 j.2

/-- The functional label is still to the right. -/
noncomputable def early (s : Word) := Matrix.of fun (i : Index) (j : Index × Label) =>
  mixed K (mix s i.1 j.1.1) i.2 j.1.2 j.2

/-- The functional label has moved to the left. -/
noncomputable def late (s : Word) := Matrix.of fun (i : Index × Label) (j : Index) =>
  mixed K (mix s i.1.1 j.1) i.1.2 j.2 i.2

theorem dual_rank (s : Word) : (dualGrid K s).rank = (regular K (flip s)).rank := by
  have he : dualGrid K s = (regular K (flip s)).transpose := by
    ext i j
    simp only [dualGrid, regular, dual_eq, transpose_apply, of_apply, mix_flip]
  rw [he, rank_transpose]

theorem early_rank (s : Word) : (early K s).rank = (dualGrid K s).rank := by
  apply le_antisymm
  · have he : Submodule.span K (Set.range (early K s).col) ≤
        Submodule.span K (Set.range (dualGrid K s).col) := by
      apply Submodule.span_le.mpr
      rintro _ ⟨⟨⟨a,r⟩,f⟩,rfl⟩
      by_cases hr : r = 0
      · apply Submodule.subset_span
        refine ⟨(a,f),?_⟩
        funext i
        simp [Matrix.col, early, dualGrid,hr,mixed_unit]
      by_cases hf : r = f
      · apply Submodule.subset_span
        refine ⟨(a,0),?_⟩
        funext i
        simp only [Matrix.col,transpose_apply,early,dualGrid,of_apply,mixed_nonunit K _ _ _ _ hr,ite_eq_left hf]
      · have hz : (early K s).col ((a,r),f) = 0 := by
          funext i
          simp only [Matrix.col,transpose_apply,early,of_apply,mixed_nonunit K _ _ _ _ hr,ite_eq_right hf,Pi.zero_apply]
        rw [hz]
        exact Submodule.zero_mem _
    rw [← finrank_span_range_col, ← finrank_span_range_col]
    exact Submodule.finrank_mono he
  · have he : dualGrid K s = (early K s).submatrix id (fun j => ((j.1,0),j.2)) := by
      ext i j
      simp [dualGrid,early,mixed_unit]
    rw [he]
    exact rank_submatrix_le ..

theorem late_rank (s : Word) : (late K s).rank = (regular K s).rank := by
  have he : late K s = (early K (flip s)).transpose := by
    ext i j
    simp only [late, early, transpose_apply, of_apply, mix_flip]
    exact mixed_swap K _ _ _ _
  rw [he,rank_transpose,early_rank,dual_rank,flip_flip]

end TTOrder.SwitchExample
