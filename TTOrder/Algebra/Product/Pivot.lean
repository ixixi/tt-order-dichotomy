module

public import TTOrder.Upper.Implication

/-! One pivot for every cut in the cube. Normalization multiplies the
selected minor on the right by the inverse of the same base minor. -/

@[expose] public section
namespace TTOrder.Product

open Matrix

variable {I K : Type} [Fintype I] [DecidableEq I] [Field K] {n : I → ℕ}
  {T : Tensor K n} {C D S B : Finset I} {k : ℕ}

def splice (S : Finset I) (z w : Covectors K n) : Covectors K n :=
  fun i => if i ∈ S then z i else w i

omit [Fintype I] [Field K] in
@[simp] theorem splice_self (S : Finset I) (z : Covectors K n) : splice S z z = z := by
  funext i
  simp [splice]

/-- The row and column selections stay fixed when the product covectors vary. -/
structure Pivot (T : Tensor K n) (C D : Finset I) (k : ℕ) where
  disj : Disjoint C D
  base : Covectors K n
  a : Fin k → Cells n C
  b : Fin k → Cells n D
  det : ((contracted T C D disj base).submatrix a b).det ≠ 0

theorem pivot_of_base (hd : Disjoint C D) (z : Covectors K n)
    (he : (contracted T C D hd z).rank = k) :
    ∃ p : Pivot T C D k, p.base = z := by
  subst k
  obtain ⟨a,b,h⟩ := rank_minor (contracted T C D hd z)
  exact ⟨⟨hd,z,a,b,h⟩,rfl⟩

theorem pivot_of_partial (hd : Disjoint C D) (he : partialRank T C D = k) :
    Nonempty (Pivot T C D k) := by
  obtain ⟨z,hz⟩ := partialRank_attained T hd
  obtain ⟨p,_⟩ := pivot_of_base hd z (hz.trans he)
  exact ⟨p⟩

namespace Pivot

variable (p : Pivot T C D k)

def A (z : Covectors K n) := contracted T C D p.disj z

def minor := (p.A p.base).submatrix p.a p.b

noncomputable def U := (p.A p.base).submatrix id p.b * p.minor⁻¹
def W := (p.A p.base).submatrix p.a id
noncomputable def F (z : Covectors K n) := (p.A z).submatrix p.a p.b * p.minor⁻¹

noncomputable def factor (B : Finset I) (z : Covectors K n) :=
  p.F (splice B z p.base)

theorem unit_det : IsUnit p.minor.det := isUnit_iff_ne_zero.mpr p.det

@[simp] theorem normalized : p.F p.base = 1 := mul_nonsing_inv _ p.unit_det

@[simp] theorem factor_base (B : Finset I) : p.factor B p.base = 1 := by
  simp [factor]

theorem congr_A {z w : Covectors K n} (he : ∀ i, i ∉ C → i ∉ D → z i = w i) :
    p.A z = p.A w := by
  ext l r
  apply Finset.sum_congr rfl
  intro x _
  congr 1
  apply Finset.prod_congr rfl
  intro i _
  by_cases hc : i ∈ C
  · simp [weight,hc]
  by_cases hd : i ∈ D
  · simp [weight,hd]
  simp [weight,hc,hd,he i hc hd]

theorem congr_F {z w : Covectors K n} (he : ∀ i, i ∉ C → i ∉ D → z i = w i) :
    p.F z = p.F w := by
  rw [F, F, p.congr_A he]

theorem congr_factor {z w : Covectors K n} (he : ∀ i ∈ B, z i = w i) :
    p.factor B z = p.factor B w := by
  apply p.congr_F
  intro i _ _
  by_cases hi : i ∈ B
  · simp [splice,hi,he i hi]
  · simp [splice,hi]

/-- Factor each side of a mixed evaluation through the cut S. -/
theorem split_eval (hl : C ⊆ S) (hr : Disjoint S D) (z w : Covectors K n) :
    p.A (splice S z w) = leftWeights S C z * (flatten T S * rightWeights S D w) := by
  have e₁ : leftWeights S C (splice S z w) = leftWeights S C z := by
    ext l x
    apply Finset.prod_congr rfl
    intro i _
    simp [weight,splice,i.property]
  have e₂ : rightWeights S D (splice S z w) = rightWeights S D w := by
    ext y r
    apply Finset.prod_congr rfl
    intro i _
    simp [weight,splice,i.property]
  rw [A, contracted_eq_mul T p.disj _ hl hr, e₁, e₂]

/-- A nonsingular common pivot in the upper left corner determines the
lower right corner of every rectangle across a tight cut. -/
theorem split_A (hl : C ⊆ S) (hr : Disjoint S D) (hk : cutRank T S ≤ k)
    (z w : Covectors K n) :
    p.A (splice S z w) = (p.A (splice S z p.base)).submatrix id p.b * p.minor⁻¹ *
      (p.A (splice S p.base w)).submatrix p.a id := by
  let M := fromBlocks (p.A p.base) (p.A (splice S p.base w))
    (p.A (splice S z p.base)) (p.A (splice S z w))
  have hM : M.rank ≤ k := by
    unfold M
    rw [p.split_eval hl hr, p.split_eval hl hr, p.split_eval hl hr,
      A, contracted_eq_mul T p.disj p.base hl hr,
      ← fromRows_mul_fromCols, ← mul_fromCols]
    exact (rank_mul_le_right ..).trans ((rank_mul_le_left ..).trans hk)
  have e := Grid.pivot_factor M (a := Sum.inl ∘ p.a) (b := Sum.inl ∘ p.b) hM p.det
  have h := congrArg (fun N : Matrix (Cells n C ⊕ Cells n C) (Cells n D ⊕ Cells n D) K =>
    N.submatrix Sum.inr Sum.inr) e
  rw [submatrix_mul _ _ _ id _ Function.bijective_id,
    submatrix_mul _ _ _ id _ Function.bijective_id] at h
  exact h

theorem split_F (hl : C ⊆ S) (hr : Disjoint S D) (hk : cutRank T S ≤ k)
    (z w : Covectors K n) :
    p.F (splice S z w) = p.F (splice S z p.base) * p.F (splice S p.base w) := by
  unfold F
  rw [p.split_A hl hr hk, submatrix_mul _ _ _ id _ Function.bijective_id,
    submatrix_mul _ _ _ id _ Function.bijective_id]
  simp only [submatrix_submatrix, Function.comp_id, Function.id_comp, submatrix_id_id, Matrix.mul_assoc]

/-- Full outside matrices are restored using the extreme cuts only. -/
theorem restore (hc : cutRank T C ≤ k) (hd : cutRank T D ≤ k) (z : Covectors K n) :
    p.A z = p.U * p.F z * p.W := by
  have e := p.split_A (Finset.Subset.refl C) p.disj hc p.base z
  rw [splice_self, p.congr_A (z := splice C p.base z) (w := z)
    (fun i hi _ => by simp [splice,hi])] at e
  have h := p.split_A (S := Dᶜ) (fun i hi => Finset.mem_compl.mpr
    (Finset.disjoint_left.mp p.disj hi)) disjoint_compl_left
    (by rwa [cutRank_compl]) z p.base
  rw [splice_self, p.congr_A (z := splice Dᶜ z p.base) (w := z)
    (fun i _ hi => by simp [splice,hi])] at h
  rw [e, h, submatrix_mul _ _ _ id _ Function.bijective_id,
    submatrix_mul _ _ _ id _ Function.bijective_id]
  simp only [U, W, F, submatrix_submatrix, Function.comp_id, Function.id_comp,
    submatrix_id_id, Matrix.mul_assoc]

theorem U_pivot : p.U.submatrix p.a id = 1 := by
  unfold U
  rw [submatrix_mul _ _ _ id _ Function.bijective_id]
  exact p.normalized

theorem W_pivot : p.W.submatrix id p.b = p.minor := rfl

theorem rank_U : p.U.rank = k := by
  have h := p.U.rank_submatrix_le p.a id
  rw [p.U_pivot, rank_one, Fintype.card_fin] at h
  exact le_antisymm ((rank_le_card_width _).trans_eq (Fintype.card_fin _)) h

theorem rank_W : p.W.rank = k := by
  have h := p.W.rank_submatrix_le id p.b
  rw [p.W_pivot, rank_of_det_ne_zero (show p.minor.det ≠ 0 from p.det), Fintype.card_fin] at h
  exact le_antisymm ((rank_le_card_height _).trans_eq (Fintype.card_fin _)) h

/-- The outside rows and columns separate arbitrary matrices on the pivot. -/
theorem separate {X Y : Matrix (Fin k) (Fin k) K}
    (h : p.U * X * p.W = p.U * Y * p.W) : X = Y := by
  have he := congrArg (fun M : Matrix (Cells n C) (Cells n D) K => M.submatrix p.a p.b) h
  simp only [submatrix_mul _ _ _ id _ Function.bijective_id, p.U_pivot, p.W_pivot,
    submatrix_id_id, Matrix.one_mul] at he
  have eq := congrArg (· * p.minor⁻¹) he
  rwa [mul_nonsing_inv_cancel_right _ _ p.unit_det, mul_nonsing_inv_cancel_right _ _ p.unit_det] at eq

end Pivot
end TTOrder.Product
