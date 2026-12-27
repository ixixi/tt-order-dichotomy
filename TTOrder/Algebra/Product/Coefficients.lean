module

public import TTOrder.Algebra.Product.Factors

/-! Coordinate coefficients and the span of product evaluations coincide.
This argument does not need an infinite field. -/

@[expose] public section
namespace TTOrder.Product.Pivot

open Matrix

variable {I K : Type} [Fintype I] [DecidableEq I] [Field K] {n : I → ℕ}
  {T : Tensor K n} {C D B : Finset I} {k : ℕ} (p : Pivot T C D k)

/-- A coefficient is obtained by specializing just the axes of B. -/
noncomputable def coefficient (B : Finset I) (x : Cells n B) :=
  p.F (weight B x p.base)

def monomial (z : Covectors K n) (x : Cells n B) :=
  ∏ i, if hi : i ∈ B then z i (x ⟨i,hi⟩) else 1

private theorem expand_A (hl : Disjoint C B) (hr : Disjoint B D) (z : Covectors K n) :
    p.A (splice B z p.base) =
      ∑ x : Cells n B, monomial z x • p.A (weight B x p.base) := by
  ext l r
  simp only [A, contracted, Matrix.sum_apply, Matrix.smul_apply, Matrix.of_apply,
    smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm (s := Finset.univ (α := Cells n B))]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.sum_eq_single ((fun i => a i) : Cells n B)]
  · rw [mul_left_comm, monomial, ← Finset.prod_mul_distrib]
    congr 1
    apply Finset.prod_congr rfl
    intro i _
    by_cases hi : i ∈ B
    · simp [weight,splice,hi,Finset.disjoint_right.mp hl hi,Finset.disjoint_left.mp hr hi]
    · simp [weight,splice,hi]
  · intro x _ hx
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hx
    have hxi : a i ≠ x i := Ne.symm hi
    apply mul_eq_zero_of_right
    apply mul_eq_zero_of_right
    apply Finset.prod_eq_zero (Finset.mem_univ i.val)
    simp [weight,i.property,Finset.disjoint_right.mp hl i.property,
      Finset.disjoint_left.mp hr i.property,hxi]
  · simp

theorem expand (hl : Disjoint C B) (hr : Disjoint B D) (z : Covectors K n) :
    p.factor B z = ∑ x : Cells n B, monomial z x • p.coefficient B x := by
  have he : (p.A (splice B z p.base)).submatrix p.a p.b =
      ∑ x : Cells n B, monomial z x • (p.A (weight B x p.base)).submatrix p.a p.b := by
    ext i j
    rw [p.expand_A hl hr]
    simp only [submatrix_apply, Matrix.sum_apply, Matrix.smul_apply]
  rw [factor,F,he,Matrix.sum_mul]
  simp only [coefficient, F, Matrix.smul_mul]

theorem coefficient_span (hl : Disjoint C B) (hr : Disjoint B D) :
    p.V B = Submodule.span K (Set.range (p.coefficient B)) := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨z,rfl⟩
    exact (Submodule.mem_span_range_iff_exists_fun K).mpr ⟨monomial z, (p.expand hl hr z).symm⟩
  · apply Submodule.span_mono
    rintro _ ⟨x,rfl⟩
    refine ⟨weight B x p.base, ?_⟩
    apply p.congr_F
    intro i _ _
    by_cases hi : i ∈ B
    · simp [splice, hi]
    · funext v; simp [splice,weight,hi]

end TTOrder.Product.Pivot
