module

public import TTOrder.Cost.Oracle.Grid

/-! Tests using j product evaluations on each side and *one* common
outside evaluation. -/

@[expose] public section
namespace TTOrder.Oracle

variable {I K : Type} [Fintype I] [DecidableEq I] [Field K] {n : I → ℕ}
  {L R : Finset I} {j : ℕ}

def scalar (T : Tensor K n) (z : Covectors K n) : K :=
  ∑ x, T x * ∏ i, z i (x i)

def probes (u v : Fin j → Covectors K n) (z : Covectors K n) (L R : Finset I)
    (a b : Fin j) : Covectors K n :=
  fun i => if i ∈ L then u a i else if i ∈ R then v b i else z i

def testMatrix (T : Tensor K n) (L R : Finset I)
    (u v : Fin j → Covectors K n) (z : Covectors K n) : Matrix (Fin j) (Fin j) K :=
  Matrix.of fun a b => scalar T (probes u v z L R a b)

theorem testMatrix_le (T : Tensor K n) (hd : Disjoint L R)
    (u v : Fin j → Covectors K n) (z : Covectors K n) :
    (testMatrix T L R u v z).rank ≤ (contracted T L R hd z).rank := by
  let e : Cells n ∅ := fun i => (Finset.notMem_empty _ i.property).elim
  let P : Matrix (Fin j) (Cells n L) K := Matrix.of fun a => leftWeights L ∅ (u a) e
  let Q : Matrix (Fin j) (Cells n R) K := Matrix.of fun b => leftWeights R ∅ (v b) e
  have he : testMatrix T L R u v z = P * contracted T L R hd z * Q.transpose := by
    ext a b
    let w := probes u v z L R a b
    have h0 : testMatrix T L R u v z a b = contracted T ∅ ∅ (by simp) w e e := by
      simp [testMatrix,scalar,contracted,weight,w]
    have hm : contracted T L R hd w = contracted T L R hd z := by
      ext l r
      apply Finset.sum_congr rfl
      intro x _
      congr 1
      apply Finset.prod_congr rfl
      intro i _
      by_cases hl : i ∈ L <;> by_cases hr : i ∈ R <;> simp [weight,w,probes,hl,hr]
    rw [h0, contracted_enlarge T _ hd w (Finset.empty_subset _) (Finset.empty_subset _), hm,
      Matrix.mul_apply, Matrix.mul_apply]
    apply Finset.sum_congr rfl
    intro y _
    congr 1
    · rw [Matrix.mul_apply, Matrix.mul_apply]
      apply Finset.sum_congr rfl
      intro x _
      congr 1
      apply Finset.prod_congr rfl
      intro i _
      simp [weight,w,probes,i.property]
    · simp only [Matrix.transpose_apply]
      apply Finset.prod_congr rfl
      intro i _
      simp [weight,w,probes,i.property,Finset.disjoint_right.mp hd i.property]
  rw [he]
  exact (Matrix.rank_mul_le_left ..).trans (Matrix.rank_mul_le_right ..)

theorem testMatrix_iff (T : Tensor K n) (hd : Disjoint L R) :
    j ≤ partialRank T L R ↔ ∃ (z : Covectors K n) (u v : Fin j → Covectors K n),
      (testMatrix T L R u v z).det ≠ 0 := by
  constructor
  · intro h
    obtain ⟨z,hz⟩ := partialRank_attained T hd
    obtain ⟨r,c,hm⟩ := (minor_iff _).mp (h.trans_eq hz.symm)
    let u := fun a => weight L (r a) z
    let v := fun b => weight R (c b) z
    refine ⟨z,u,v,?_⟩
    suffices testMatrix T L R u v z = (contracted T L R hd z).submatrix r c by rwa [this]
    ext a b
    apply Finset.sum_congr rfl
    intro x _
    congr 1
    apply Finset.prod_congr rfl
    intro i _
    by_cases hl : i ∈ L <;> by_cases hr : i ∈ R <;> simp [probes,weight,u,v,hl,hr]
  · rintro ⟨z,u,v,h⟩
    have he := (testMatrix_le T hd u v z).trans (rank_le_partialRank T hd z)
    rwa [Matrix.rank_of_det_ne_zero h,Fintype.card_fin] at he

end TTOrder.Oracle
