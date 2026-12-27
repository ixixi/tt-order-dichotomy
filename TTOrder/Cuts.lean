module

public import TTOrder.Basic

/-! Partial assignments, symmetry and the two endpoint cuts. -/

@[expose] public section
namespace TTOrder

variable {I K : Type} {n : I → ℕ}

/-- Partial coordinates on a finite set of axes. -/
abbrev Cells (n : I → ℕ) (S : Finset I) := (i : {i // i ∈ S}) → Fin (n i)

/-- Relabel partial coordinates by a logically equivalent membership test. -/
def relabel (n : I → ℕ) {P Q : I → Prop} (h : ∀ i, P i ↔ Q i) :
    ((i : Subtype P) → Fin (n i)) ≃ ((i : Subtype Q) → Fin (n i)) where
  toFun x i := x ⟨i, (h i).mpr i.property⟩
  invFun x i := x ⟨i, (h i).mp i.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

variable [Fintype I] [DecidableEq I] [Field K]

/-- Interchanging the sides transposes the matrix up to relabelling. -/
theorem cutRank_compl (T : Tensor K n) (S : Finset I) :
    cutRank T Sᶜ = cutRank T S := by
  let a := relabel n (P := fun i => i ∈ Sᶜ) (Q := fun i => i ∉ S)
    (fun _ => Finset.mem_compl)
  let b := relabel n (P := fun i => i ∉ Sᶜ) (Q := fun i => i ∈ S)
    (fun _ => by simp)
  have he : flatten T Sᶜ = (flatten T S).transpose.submatrix a b := by
    ext x y
    simp only [flatten, Matrix.submatrix_apply, Matrix.transpose_apply, Matrix.of_apply]
    congr 1
    funext i
    by_cases hi : i ∈ S
    · rw [dite_eq_right (by simpa using hi), dite_eq_left hi]; rfl
    · rw [dite_eq_left (Finset.mem_compl.mpr hi), dite_eq_right hi]; rfl
  unfold cutRank
  rw [he, Matrix.rank_submatrix, Matrix.rank_transpose]

omit [Fintype I] in
theorem cutRank_empty_le_one (T : Tensor K n) : cutRank T ∅ ≤ 1 := by
  refine (flatten T ∅).rank_le_card_height.trans ?_
  refine Fintype.card_le_one_iff_subsingleton.mpr ⟨?_⟩
  intro x y
  funext i
  exact (Finset.notMem_empty _ i.property).elim

theorem cutRank_univ_le_one (T : Tensor K n) : cutRank T Finset.univ ≤ 1 := by
  simpa [cutRank_compl] using (show cutRank T (∅ : Finset I)ᶜ ≤ 1 from
    (cutRank_compl T ∅).trans_le (cutRank_empty_le_one T))

omit [Fintype I] in
theorem cutRank_zero (S : Finset I) : cutRank (0 : Tensor K n) S = 0 := by
  exact Matrix.rank_zero (m := Cells n S) (n := (i : {i // i ∉ S}) → Fin (n i)) (R := K)

end TTOrder
