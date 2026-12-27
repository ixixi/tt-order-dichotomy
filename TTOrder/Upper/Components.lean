module

public import TTOrder.Upper.Components.Paths

/-! Partial ranks within an independent factor. A nonzero coordinate
restriction outside the factor preserves every internal test. -/

@[expose] public section
namespace TTOrder

variable {I K : Type} [Fintype I] [DecidableEq I] [Field K] {n : I → ℕ}
  {T U : Tensor K n} {C L R : Finset I} {a : Coord n}

private def pin (C : Finset I) (a : Coord n) (z : Covectors K n) : Covectors K n :=
  fun i v => if i ∈ C then z i v else if v = a i then 1 else 0

private def innerWeight (C : Finset I) (z : Covectors K n) (l : Cells n L) (r : Cells n R)
    (x : Cells n C) : K :=
  ∏ i : {i // i ∈ C}, weight L l (weight R r z) i (x i)

private def outerWeight (C : Finset I) (z : Covectors K n) (y : OtherCells n C) : K :=
  ∏ i : {i // i ∉ C}, z i (y i)

private theorem split_sum (T : Tensor K n) (hd : Disjoint L R)
    (hl : L ⊆ C) (hr : R ⊆ C) (z : Covectors K n) (l : Cells n L) (r : Cells n R) :
    contracted T L R hd z l r = ∑ x : Cells n C, ∑ y : OtherCells n C,
      T (joinCells n C (x,y)) * (innerWeight C z l r x * outerWeight C z y) := by
  rw [contracted,Matrix.of_apply,← (joinCells n C).sum_comp,Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro y _
  congr 1
  rw [← Fintype.prod_subtype_mul_prod_subtype (fun i => i ∈ C),
    Subsingleton.elim (Subtype.fintype (fun i => i ∈ C)) (Finset.Subtype.fintype C)]
  congr 1
  · apply Finset.prod_congr rfl
    intro i _
    simp [joinCells,i.property]
  · apply Finset.prod_congr rfl
    intro i _
    have hL : i.val ∉ L := fun h => i.property (hl h)
    have hR : i.val ∉ R := fun h => i.property (hr h)
    simp [joinCells,i.property,weight,hL,hR]

private theorem pin_sum (U : Tensor K n) (hd : Disjoint L R)
    (hl : L ⊆ C) (hr : R ⊆ C) (z : Covectors K n) (l : Cells n L) (r : Cells n R) :
    contracted U L R hd (pin C a z) l r = ∑ x : Cells n C,
      U (joinCells n C (x,fun i => a i)) * innerWeight C z l r x := by
  rw [split_sum U hd hl hr]
  apply Finset.sum_congr rfl
  intro x _
  rw [Finset.sum_eq_single (fun i : {i // i ∉ C} => a i)]
  · have ho : outerWeight C (pin C a z) (fun i => a i) = 1 := by
      apply Finset.prod_eq_one
      intro i _
      simp [pin,i.property]
    rw [ho,mul_one]
    congr 1
    apply Finset.prod_congr rfl
    intro i _
    simp [pin,weight,i.property]
  · intro y _ hy
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hy
    apply mul_eq_zero_of_right
    apply mul_eq_zero_of_right
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    simp [pin,i.property,hi]
  · simp

private theorem transfer (ha : T a ≠ 0) (hc : cutRank T C ≤ 1)
    (he : ∀ x, T (patch C x a) = U (patch C x a))
    (hd : Disjoint L R) (hl : L ⊆ C) (hr : R ⊆ C) :
    partialRank T L R ≤ partialRank U L R := by
  obtain ⟨z,hz⟩ := partialRank_attained T hd
  let d := ∑ y : OtherCells n C, T (joinCells n C (fun i => a i,y)) * outerWeight C z y
  let M := contracted U L R hd (pin C a z)
  have hm : T a • contracted T L R hd z = d • M := by
    ext l r
    rw [Matrix.smul_apply,Matrix.smul_apply,smul_eq_mul,smul_eq_mul,split_sum T hd hl hr]
    unfold M
    rw [pin_sum U hd hl hr,mul_comm d]
    rw [Finset.mul_sum,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro x _
    unfold d
    rw [Finset.mul_sum,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro y _
    let v := joinCells n C (x,y)
    have h₁ : patch C v a = joinCells n C (x,fun i => a i) := by
      funext i
      by_cases hi : i ∈ C <;> simp [v,patch,joinCells,hi]
    have h₂ : patch C a v = joinCells n C (fun i => a i,y) := by
      funext i
      by_cases hi : i ∈ C <;> simp [v,patch,joinCells,hi]
    rw [← mul_assoc, mul_comm (T a),rank_one_exchange hc v a,he,h₁,h₂]
    ring
  rw [← hz, ← Matrix.rank_smul_of_mem_nonZeroDivisors _
    (mem_nonZeroDivisors_of_ne_zero ha),hm]
  by_cases h : d = 0
  · simp [h]
  rw [Matrix.rank_smul_of_mem_nonZeroDivisors _ (mem_nonZeroDivisors_of_ne_zero h)]
  exact rank_le_partialRank U hd _

theorem axisFactor_partialRank (ha : T a ≠ 0) (hc : cutRank T C ≤ 1)
    (hd : Disjoint L R) (hl : L ⊆ C) (hr : R ⊆ C) :
    partialRank (axisFactor T a C) L R = partialRank T L R := by
  have hn : axisFactor T a C a ≠ 0 := by
    have e : patch C a a = a := by funext i; simp [patch]
    simpa only [axisFactor,e] using ha
  have hs : cutRank (axisFactor T a C) C ≤ 1 := by
    rwa [axisFactor_rank ha hc,Finset.inter_self]
  have he (x) : axisFactor T a C (patch C x a) = T (patch C x a) := by
    unfold axisFactor
    congr 1
    funext i
    by_cases hi : i ∈ C <;> simp [patch,hi]
  exact le_antisymm (transfer hn hs he hd hl hr) (transfer ha hc (fun x => (he x).symm) hd hl hr)

/-- The factor passed to a single-component search satisfies the internal
lower bound on all disjoint nonempty groups. -/
theorem factor_partialRank_ge_two [Infinite K] (ha : T a ≠ 0) (hc : C ∈ components T)
    (hl : L ⊆ C) (hr : R ⊆ C) (hd : Disjoint L R) (hL : L.Nonempty) (hR : R.Nonempty) :
    2 ≤ partialRank (axisFactor T a C) L R := by
  rw [axisFactor_partialRank ha (component_rank (ne_zero_of_entry ha) hc).le hd hl hr]
  exact component_partialRank hc hl hr hd hL hR

end TTOrder
