module

public import TTOrder.Algebra.Open.Observe
public import TTOrder.Algebra.Open.Diagonal

/-! Testing a cut with the same outside evaluations on both sides. -/

@[expose] public section
namespace TTOrder.Product

open Matrix

variable {I K : Type} [Fintype I] [DecidableEq I] [Field K] {n : I → ℕ}
  {T : Tensor K n} {C D : Finset I} {k : ℕ} {J : Type} [Fintype J]

theorem splice_rank (T : Tensor K n) (S : Finset I) (x y : J → Covectors K n) :
    (Matrix.of fun i j => Oracle.scalar T (splice S (x i) (y j))).rank ≤ cutRank T S := by
  let P : Matrix J (Cells n S) K := Matrix.of fun i => leftWeights S ∅ (x i) (vacant n)
  let Q : Matrix (OtherCells n S) J K :=
    Matrix.of fun d j => rightWeights S ∅ (y j) d (vacant n)
  have h : (Matrix.of fun i j => Oracle.scalar T (splice S (x i) (y j))) =
      P * (flatten T S * Q) := by
    ext i j
    let q := splice S (x i) (y j)
    have h₀ : Oracle.scalar T q = contracted T ∅ ∅ (by simp) q (vacant n) (vacant n) := by
      simp [Oracle.scalar,contracted,weight]
    rw [of_apply,h₀,contracted_eq_mul T _ _ (Finset.empty_subset S) (by simp),
      Matrix.mul_apply,Matrix.mul_apply]
    apply Finset.sum_congr rfl
    intro a _
    congr 1
    · apply Finset.prod_congr rfl
      intro u _
      simp [q,splice,weight,u.property]
    · rw [Matrix.mul_apply,Matrix.mul_apply]
      apply Finset.sum_congr rfl
      intro b _
      congr 1
      apply Finset.prod_congr rfl
      intro v _
      simp [q,splice,weight,v.property]
  rw [h]
  exact (rank_mul_le_right ..).trans (rank_mul_le_left ..)

namespace Pivot

variable (p : Pivot T C D k)

noncomputable def value (z : Covectors K n) (M : Matrix (Fin k) (Fin k) K) :=
  observe z (p.U * M * p.W)

theorem value_sub (z : Covectors K n) (M N : Matrix (Fin k) (Fin k) K) :
    p.value z (M-N) = p.value z M - p.value z N := by
  simp only [value,Matrix.mul_sub,Matrix.sub_mul,observe_sub]

theorem value_family [Infinite K] (M : J → Matrix (Fin k) (Fin k) K)
    (hm : ∀ i, M i ≠ 0) :
    ∃ z : Covectors K n, ∀ i, p.value z (M i) ≠ 0 := by
  refine simultaneous p.disj (fun i => p.U * M i * p.W) (fun i h => hm i (p.separate ?_))
  rw [h,Matrix.mul_zero,Matrix.zero_mul]

theorem value_rank (hc : cutRank T C ≤ k) (hd : cutRank T D ≤ k)
    (S : Finset I) (z : Covectors K n) (x y : J → Covectors K n) :
    (Matrix.of fun i j => p.value z (p.F (splice S (x i) (y j)))).rank ≤ cutRank T S := by
  have he : (Matrix.of fun i j => p.value z (p.F (splice S (x i) (y j)))) =
      Matrix.of fun i j => Oracle.scalar T (splice S (splice (C ∪ D) z (x i))
        (splice (C ∪ D) z (y j))) := by
    ext i j
    have e : splice S (splice (C ∪ D) z (x i)) (splice (C ∪ D) z (y j)) =
        splice (C ∪ D) z (splice S (x i) (y j)) := by
      funext a
      by_cases h : a ∈ S <;> simp [splice,h]
    rw [of_apply,of_apply,e,observe_contract T p.disj,value,← p.restore hc hd]
    rfl
  rw [he]
  exact splice_rank ..

theorem background_rank (z : Covectors K n) (A B : J → Matrix (Fin k) (Fin k) K) :
    (Matrix.of fun i j => p.value z (A i * B j)).rank ≤ k := by
  let P := leftWeights C ∅ z * p.U
  let Q := p.W * (leftWeights D ∅ z).transpose
  let R : Matrix J (Fin k) K := Matrix.of fun i => (P * A i) (vacant n)
  let S : Matrix (Fin k) J K := Matrix.of fun t j => (B j * Q) t (vacant n)
  have e : (Matrix.of fun i j => p.value z (A i * B j)) = R * S := by
    ext i j
    change (leftWeights C ∅ z * (p.U * (A i * B j) * p.W) *
      (leftWeights D ∅ z).transpose) (vacant n) (vacant n) = _
    have he : leftWeights C ∅ z * (p.U * (A i * B j) * p.W) *
        (leftWeights D ∅ z).transpose = P * A i * (B j * Q) := by
      simp only [P,Q,Matrix.mul_assoc]
    rw [he,Matrix.mul_apply,Matrix.mul_apply]
    rfl
  rw [e]
  exact (rank_mul_le_left ..).trans ((rank_le_card_width _).trans_eq (Fintype.card_fin _))

end Pivot
end TTOrder.Product
