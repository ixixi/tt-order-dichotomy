module

public import TTOrder.Upper.Monotone

/-! The empty test is already positive for a nonzero tensor. At a complete
cut, the test is the flattening up to renaming columns. -/

@[expose] public section
namespace TTOrder

variable {I K : Type} [Fintype I] [DecidableEq I] [Field K] {n : I → ℕ}
  {L R : Finset I} {T : Tensor K n}

/-- Specializing all free axes to coordinates recovers the tensor entry. -/
theorem contracted_coordinate (T : Tensor K n) (hd : Disjoint L R) (a : Coord n) :
    contracted T L R hd (fun i v => if v = a i then 1 else 0)
      (fun i => a i) (fun i => a i) = T a := by
  rw [contracted, Matrix.of_apply, Finset.sum_eq_single a]
  · have e : (∏ i, weight L (fun i => a i)
        (weight R (fun i => a i) (fun i v => if v = a i then (1:K) else 0)) i (a i)) = 1 := by
      apply Finset.prod_eq_one
      intro i _
      by_cases hl : i ∈ L <;> by_cases hr : i ∈ R <;> simp [weight, hl, hr]
    rw [e, mul_one]
  · intro b _ hb
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hb
    apply mul_eq_zero_of_right
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    by_cases hl : i ∈ L <;> by_cases hr : i ∈ R <;> simp [weight, hl, hr, hi]
  · simp

theorem partialRank_pos (h : T ≠ 0) (hd : Disjoint L R) : 1 ≤ partialRank T L R := by
  obtain ⟨a,ha⟩ := Function.ne_iff.mp h
  let z : Covectors K n := fun i v => if v = a i then 1 else 0
  let M := contracted T L R hd z
  apply le_trans _ (rank_le_partialRank T hd z)
  change 0 < M.rank
  by_contra! hm
  rw [← Matrix.finrank_span_range_col] at hm
  have he := Submodule.finrank_eq_zero.mp (Nat.eq_zero_of_le_zero hm)
  have hc := Submodule.subset_span (R := K)
    (Set.mem_range_self (f := M.col) (fun i => a i))
  rw [he] at hc
  have hzero : M.col (fun i => a i) = 0 := hc
  apply ha
  change T a = 0
  rw [← contracted_coordinate T hd a]
  exact congrFun hzero (fun i => a i)

theorem partialRank_empty (h : T ≠ 0) : partialRank T ∅ ∅ = 1 :=
  le_antisymm ((partialRank_sound T (Finset.Subset.refl _) (by simp)).trans
    (cutRank_empty_le_one T)) (partialRank_pos h (by simp))

theorem contracted_compl_rank (T : Tensor K n) (L : Finset I) (z : Covectors K n) :
    (contracted T L Lᶜ disjoint_compl_right z).rank = cutRank T L := by
  let e := relabel n (P := fun i => i ∈ Lᶜ) (Q := fun i => i ∉ L)
    (fun _ => Finset.mem_compl)
  have hm : contracted T L Lᶜ disjoint_compl_right z =
      (flatten T L).submatrix (Equiv.refl _) e := by
    rw [contracted_eq_mul T _ z (Finset.Subset.refl L) disjoint_compl_right,
      leftWeights_self, Matrix.one_mul]
    ext l r
    rw [Matrix.mul_apply, Finset.sum_eq_single (e r)]
    · suffices rightWeights L Lᶜ z (e r) r = 1 by rw [this, mul_one]; rfl
      apply Finset.prod_eq_one
      intro i _
      simp [weight, e, relabel, Finset.mem_compl.mpr i.property]
    · intro b _ hb
      obtain ⟨i,hi⟩ := Function.ne_iff.mp hb
      apply mul_eq_zero_of_right
      apply Finset.prod_eq_zero (Finset.mem_univ i)
      simp only [weight, dite_eq_left (Finset.mem_compl.mpr i.property)]
      exact ite_eq_right hi
    · simp
  rw [hm, Matrix.rank_submatrix]
  rfl

theorem partialRank_compl (T : Tensor K n) (L : Finset I) : partialRank T L Lᶜ = cutRank T L := by
  obtain ⟨z,hz⟩ := partialRank_attained T (disjoint_compl_right (a := L))
  exact hz.symm.trans (contracted_compl_rank T L z)

theorem partialRank_one_side (h : T ≠ 0) (L : Finset I) : partialRank T L ∅ = 1 := by
  rw [partialRank_swap]
  exact le_antisymm ((partialRank_sound T (Finset.Subset.refl _) (by simp)).trans
    (cutRank_empty_le_one T)) (partialRank_pos h (by simp))

end TTOrder
