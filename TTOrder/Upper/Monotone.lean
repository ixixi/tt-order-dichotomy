module

public import TTOrder.Upper.Threshold

/-! Retaining more axes factors the original test through a larger matrix.
All statements in this file hold even over a small evaluation field. -/

@[expose] public section
namespace TTOrder

variable {I K : Type} [Fintype I] [DecidableEq I] [Field K] {n : I → ℕ}
  {L R A B : Finset I}

theorem contracted_swap (T : Tensor K n) (hd : Disjoint L R) (z : Covectors K n) :
    contracted T R L hd.symm z = (contracted T L R hd z).transpose := by
  ext x y
  simp only [Matrix.transpose_apply, contracted, Matrix.of_apply]
  apply Finset.sum_congr rfl
  intro a _
  congr 1
  apply Finset.prod_congr rfl
  intro i _
  by_cases h : i ∈ L
  · simp [weight, h, Finset.disjoint_left.mp hd h]
  · simp [weight, h]

theorem contracted_enlarge_left (T : Tensor K n) (hd : Disjoint L R) (ha : Disjoint A R)
    (z : Covectors K n) (hl : L ⊆ A) :
    contracted T L R hd z = leftWeights A L z * contracted T A R ha z := by
  rw [contracted_eq_mul T hd z hl ha, contracted_eq_mul T ha z (Finset.Subset.refl A) ha,
    leftWeights_self, Matrix.one_mul]

theorem contracted_enlarge (T : Tensor K n) (hd : Disjoint L R) (hab : Disjoint A B)
    (z : Covectors K n) (hl : L ⊆ A) (hr : R ⊆ B) :
    contracted T L R hd z = leftWeights A L z * contracted T A B hab z *
      (leftWeights B R z).transpose := by
  have ha := hab.mono_right hr
  have e := contracted_enlarge_left T ha.symm hab.symm z hr
  rw [contracted_swap T ha z, contracted_swap T hab z] at e
  have e' := congrArg Matrix.transpose e
  rw [Matrix.transpose_transpose, Matrix.transpose_mul, Matrix.transpose_transpose] at e'
  rw [contracted_enlarge_left T hd ha z hl, e', Matrix.mul_assoc]

theorem rank_le_partialRank (T : Tensor K n) (hd : Disjoint L R) (z : Covectors K n) :
    (contracted T L R hd z).rank ≤ partialRank T L R := by
  rw [partialRank, dite_eq_left hd, evaluationRank]
  refine le_csSup ⟨cutRank T L, ?_⟩ ⟨z,rfl⟩
  rintro _ ⟨w,rfl⟩
  exact contracted_rank_le T hd w (Finset.Subset.refl _) hd

theorem partialRank_attained (T : Tensor K n) (hd : Disjoint L R) :
    ∃ z, (contracted T L R hd z).rank = partialRank T L R := by
  rw [partialRank, dite_eq_left hd]
  exact evaluationRank_attained T hd

theorem partialRank_mono (T : Tensor K n) (hab : Disjoint A B) (hl : L ⊆ A) (hr : R ⊆ B) :
    partialRank T L R ≤ partialRank T A B := by
  have hd := Disjoint.mono hl hr hab
  obtain ⟨z,hz⟩ := partialRank_attained T hd
  rw [← hz, contracted_enlarge T hd hab z hl hr]
  exact (Matrix.rank_mul_le_left ..).trans ((Matrix.rank_mul_le_right ..).trans
    (rank_le_partialRank T hab z))

theorem partialRank_swap (T : Tensor K n) (L R : Finset I) :
    partialRank T R L = partialRank T L R := by
  by_cases hd : Disjoint L R
  · obtain ⟨z,hz⟩ := partialRank_attained T hd
    obtain ⟨w,hw⟩ := partialRank_attained T hd.symm
    have h := rank_le_partialRank T hd.symm z
    rw [contracted_swap T hd z, Matrix.rank_transpose, hz] at h
    rw [contracted_swap T hd w, Matrix.rank_transpose] at hw
    exact le_antisymm (hw.symm.trans_le (rank_le_partialRank T hd w)) h
  · simp [partialRank, hd, show ¬ Disjoint R L from fun h => hd h.symm]

end TTOrder
