module

public import TTOrder.Upper.Components.Factor

/-! Exact multiplication of cut ranks. Repeated coordinates avoid needing
a new ordering of the row or column types at each split. -/

@[expose] public section
namespace TTOrder

variable {K : Type} [Field K]

open Matrix in
/-- Over a field, Kronecker products multiply ranks. The upper bound
follows by pivot factorization and the lower bound by the same pivots. -/
theorem rank_kronecker {m p u v : Type} [Fintype m] [Fintype p] [Fintype u] [Fintype v]
    (M : Matrix m p K) (N : Matrix u v K) :
    (kronecker M N).rank = M.rank * N.rank := by
  obtain ⟨a,b,h⟩ := rank_minor M
  obtain ⟨c,d,g⟩ := rank_minor N
  let A := M.submatrix a b
  let B := N.submatrix c d
  apply le_antisymm
  · let U := M.submatrix id b * A⁻¹
    let V := N.submatrix id d * B⁻¹
    have e : kronecker M N = kronecker U V * kronecker (M.submatrix a id) (N.submatrix c id) := by
      change kronecker M N = kroneckerMap (· * ·) U V *
        kroneckerMap (· * ·) (M.submatrix a id) (N.submatrix c id)
      rw [← mul_kronecker_mul, ← show M = U * M.submatrix a id from Grid.pivot_factor M le_rfl h,
        ← show N = V * N.submatrix c id from Grid.pivot_factor N le_rfl g]
      rfl
    rw [e]
    refine (rank_mul_le_left ..).trans ((rank_le_card_width _).trans ?_)
    simp
  · have he : kronecker A B * kronecker A⁻¹ B⁻¹ = 1 := by
      change kroneckerMap (· * ·) A B * kroneckerMap (· * ·) A⁻¹ B⁻¹ = _
      rw [← mul_kronecker_mul, mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr h),
        mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr g),one_kronecker_one]
    have hr := rank_mul_le_left (kronecker A B) (kronecker A⁻¹ B⁻¹)
    rw [he,Matrix.rank_one,Fintype.card_prod,Fintype.card_fin,Fintype.card_fin] at hr
    exact hr.trans ((kronecker M N).rank_submatrix_le (Prod.map a c) (Prod.map b d))

variable {I : Type} [Fintype I] [DecidableEq I] {n : I → ℕ}
  {T : Tensor K n} {C : Finset I} {a : Coord n}

/-- In a rank-one split, testing a cut in the coordinate factor amounts
to intersecting that cut with the retained axes. -/
theorem axisFactor_rank (ha : T a ≠ 0) (hc : cutRank T C ≤ 1) (P : Finset I) :
    cutRank (axisFactor T a C) P = cutRank T (P ∩ C) := by
  classical
  rw [← fullCut_rank _ _ a, ← fullCut_rank T _ a]
  let M := fullCut T (P ∩ C)
  let N := fullCut (axisFactor T a C) P
  have e : N = M.submatrix id (fun y => patch C y a) := by
    ext x y
    change T (patch C (patch P x y) a) = T (patch (P ∩ C) x (patch C y a))
    congr 1
    funext i
    by_cases hi : i ∈ C <;> simp [patch,hi]
  refine le_antisymm ((congrArg Matrix.rank e).trans_le (M.rank_submatrix_le ..)) ?_
  let d (y : Coord n) := T (patch C a y)
  have f : T a • M = N * Matrix.diagonal d := by
    ext x y
    rw [Matrix.smul_apply,smul_eq_mul,Matrix.mul_diagonal,mul_comm]
    change T (patch (P ∩ C) x y) * T a = T (patch C (patch P x y) a) * T (patch C a y)
    rw [rank_one_exchange hc]
    congr 2 <;> funext i <;> by_cases hi : i ∈ C <;> simp [patch,hi]
  have hr := Matrix.rank_mul_le_left N (Matrix.diagonal d)
  rw [← f, Matrix.rank_smul_of_mem_nonZeroDivisors _ (mem_nonZeroDivisors_of_ne_zero ha)] at hr
  exact hr

/-- A rank-one cut separates every cut rank into a product. -/
theorem rank_one_split (ha : T a ≠ 0) (hc : cutRank T C ≤ 1) (P : Finset I) :
    cutRank T P = cutRank T (P ∩ C) * cutRank T (P ∩ Cᶜ) := by
  let M := fullCut T P
  let U := fullCut (axisFactor T a C) P
  let V := fullCut (axisFactor T a Cᶜ) P
  let f (x : Coord n × Coord n) := patch C x.1 x.2
  have e : Matrix.kronecker U V = T a • M.submatrix f f := by
    ext ⟨x,x'⟩ ⟨y,y'⟩
    rw [Matrix.smul_apply,smul_eq_mul,mul_comm]
    change T (patch C (patch P x y) a) * T (patch Cᶜ (patch P x' y') a) =
      T (patch P (patch C x x') (patch C y y')) * T a
    rw [rank_one_exchange hc (patch P (patch C x x') (patch C y y'))]
    congr 2 <;> funext i <;> by_cases hi : i ∈ C <;> simp [patch,hi]
  have eq : (M.submatrix f f).rank = M.rank := by
    refine le_antisymm (Matrix.rank_submatrix_le ..) ?_
    let g (x : Coord n) := (x,x)
    have h : (M.submatrix f f).submatrix g g = M := by
      have fg : f ∘ g = id := by funext x i; simp [f,g,patch]
      rw [Matrix.submatrix_submatrix,fg,Matrix.submatrix_id_id]
    exact (congrArg Matrix.rank h).symm.trans_le ((M.submatrix f f).rank_submatrix_le g g)
  have he := congrArg Matrix.rank e
  change (Matrix.kronecker U V).rank = (T a • M.submatrix f f).rank at he
  rw [rank_kronecker, Matrix.rank_smul_of_mem_nonZeroDivisors _ (mem_nonZeroDivisors_of_ne_zero ha),
    eq] at he
  unfold M U V at he
  rw [fullCut_rank _ _ a,fullCut_rank _ _ a,fullCut_rank _ _ a,axisFactor_rank ha hc,
    axisFactor_rank ha ((cutRank_compl T C).trans_le hc)] at he
  exact he.symm

/-- The full cut rank is the product of the within-component ranks.
Intersections keep the original axis labels. -/
theorem components_cutRank [Infinite K] (hn : T ≠ 0) (P : Finset I) :
    cutRank T P = ∏ C ∈ components T, cutRank T (P ∩ C) := by
  obtain ⟨a,ha⟩ := Function.ne_iff.mp hn
  have aux (U : Finset (Finset I)) (hu : U ⊆ components T) :
      cutRank T (P ∩ U.biUnion id) = ∏ C ∈ U, cutRank T (P ∩ C) := by
    induction U using Finset.induction_on with
    | empty =>
      have h := partialRank_sound T (Finset.empty_subset ∅) (Finset.disjoint_empty_right _)
      rw [partialRank_empty hn] at h
      simpa using le_antisymm (cutRank_empty_le_one T) h
    | @insert C U hc ih =>
      obtain ⟨hm,hs⟩ := Finset.insert_subset_iff.mp hu
      have hd := component_disjoint_union hm hs hc
      have e : (P ∩ (C ∪ U.biUnion id)) ∩ C = P ∩ C := by
        ext i
        simp only [Finset.mem_inter,Finset.mem_union]
        tauto
      have f : (P ∩ (C ∪ U.biUnion id)) ∩ Cᶜ = P ∩ U.biUnion id := by
        ext i
        have he : i ∈ U.biUnion id → i ∉ C := fun hi => Finset.disjoint_right.mp hd hi
        simp only [Finset.mem_inter,Finset.mem_union,Finset.mem_compl]
        tauto
      rw [Finset.biUnion_insert,id_eq,Finset.prod_insert hc,
        rank_one_split (T := T) (a := a) ha (component_rank hn hm).le,e,f,ih hs]
  simpa only [components_cover,Finset.inter_univ] using aux (components T) (Finset.Subset.refl _)

theorem components_factor_rank [Infinite K] (ha : T a ≠ 0) (P : Finset I) :
    cutRank T P = ∏ C ∈ components T, cutRank (axisFactor T a C) P := by
  have hn := ne_zero_of_entry ha
  rw [components_cutRank hn P]
  exact Finset.prod_congr rfl fun _ hc => (axisFactor_rank ha (component_rank hn hc).le P).symm

end TTOrder
