module

public import TTOrder.Minors

/-! A common row and a common column save two dimensions in the
rank bound for a diagonal perturbation. -/

@[expose] public section
namespace TTOrder

open Matrix Submodule Module

variable {K J : Type} [Field K] [Fintype J]

/-- The shared first column is lost twice when passing from the two
column spaces to the column space of the difference. -/
theorem shared_pivot_bound (M N : Matrix (Option J) (Option J) K)
    (hp : M none none ≠ 0) (hc : ∀ i, M i none = N i none)
    (hr : ∀ j, M none j = N none j) :
    (M - N).rank + 2 ≤ M.rank + N.rank := by
  let U := span K (Set.range M.col)
  let V := span K (Set.range N.col)
  let R := span K (Set.range (M-N).col)
  let v := M.col none
  have hu : v ∈ U := subset_span ⟨_,rfl⟩
  have hv : v ∈ V := subset_span ⟨none, (funext hc).symm⟩
  have hv0 : v ≠ 0 := fun h => hp (congrFun h none)
  have hinf : 1 ≤ finrank K (U ⊓ V : Submodule K (Option J → K)) := by
    rw [← finrank_span_singleton (K := K) hv0]
    exact finrank_mono ((span_singleton_le_iff_mem ..).mpr ⟨hu,hv⟩)
  have hsub : R ≤ U ⊔ V := by
    apply span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact (U ⊔ V).sub_mem ((le_sup_left : U ≤ U ⊔ V) (show M.col i ∈ U from subset_span ⟨_,rfl⟩))
      ((le_sup_right : V ≤ U ⊔ V) (show N.col i ∈ V from subset_span ⟨_,rfl⟩))
  have hnot : v ∉ R := by
    have hz : R ≤ LinearMap.ker (LinearMap.proj (R := K)
        (φ := fun _ : Option J => K) none) := by
      apply span_le.mpr
      rintro _ ⟨j,rfl⟩
      exact sub_eq_zero.mpr (hr j)
    exact fun h => hp (show v none = 0 from hz h)
  have hsup : R ⊔ K ∙ v ≤ U ⊔ V :=
    sup_le hsub ((span_singleton_le_iff_mem ..).mpr ((le_sup_left : U ≤ U ⊔ V) hu))
  have h := finrank_mono hsup
  rw [finrank_sup_span_singleton hnot] at h
  have he := finrank_sup_add_finrank_inf_eq U V
  have eu : finrank K U = M.rank := finrank_span_range_col _
  have ev : finrank K V = N.rank := finrank_span_range_col _
  have er : finrank K R = (M-N).rank := finrank_span_range_col _
  omega

/-- Cross terms can be arbitrary. Only the diagonal perturbations, the
shared boundary and the rank of the background matrix are needed. -/
theorem perturbed_diagonal_bound (M N : Matrix (Option J) (Option J) K)
    (hp : M none none ≠ 0) (hc : ∀ i, M i none = N i none)
    (hr : ∀ j, M none j = N none j)
    (hoff : ∀ i j : J, i ≠ j → M (some i) (some j) = N (some i) (some j))
    (hd : ∀ i : J, M (some i) (some i) ≠ N (some i) (some i)) :
    Fintype.card J + 2 ≤ M.rank + N.rank := by
  classical
  let f := fun i => M (some i) (some i) - N (some i) (some i)
  have he : (M-N).submatrix some some = diagonal f := by
    ext i j
    by_cases h : i = j
    · subst j
      simp [f]
    · simp [h,hoff i j h]
  have hdet : (diagonal f).det ≠ 0 := by
    rw [Matrix.det_diagonal]
    exact Finset.prod_ne_zero_iff.mpr fun i _ => sub_ne_zero.mpr (hd i)
  have h := (M-N).rank_submatrix_le some some
  rw [he,rank_of_det_ne_zero hdet] at h
  exact (Nat.add_le_add_right h 2).trans (shared_pivot_bound M N hp hc hr)

end TTOrder
