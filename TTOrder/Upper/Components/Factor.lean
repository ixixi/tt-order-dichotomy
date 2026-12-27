module

public import TTOrder.Upper.Components.Partition

/-! Coordinate factors at a rank-one cut and the product over components.
A single nonzero entry normalizes all factors at once. -/

@[expose] public section
namespace TTOrder

variable {I K : Type} [Fintype I] [DecidableEq I] [Field K] {n : I → ℕ}
  {T : Tensor K n} {C D : Finset I} {a : Coord n}

/-- Retain the coordinates of x on C and those of y off C. -/
def patch (C : Finset I) (x y : Coord n) : Coord n := fun i => if i ∈ C then x i else y i

/-- Fix all axes outside C at a. The function retains the original axis
names so the same cut can be tested on the tensor and its factors. -/
def axisFactor (T : Tensor K n) (a : Coord n) (C : Finset I) : Tensor K n :=
  fun x => T (patch C x a)

/-- Repeated rows and columns let us compare cuts using the original coordinate type. -/
def fullCut (T : Tensor K n) (C : Finset I) : Matrix (Coord n) (Coord n) K :=
  Matrix.of fun x y => T (patch C x y)

omit [Fintype I] [Field K] in
theorem fullCut_eq (T : Tensor K n) (C : Finset I) :
    fullCut T C = (flatten T C).submatrix (fun x i => x i) (fun y i => y i) := rfl

theorem fullCut_rank (T : Tensor K n) (C : Finset I) (a : Coord n) :
    (fullCut T C).rank = cutRank T C := by
  apply le_antisymm
  · rw [fullCut_eq]
    exact Matrix.rank_submatrix_le ..
  let r (x : Cells n C) := joinCells n C (x,fun i => a i)
  let c (y : OtherCells n C) := joinCells n C (fun i => a i,y)
  have h : flatten T C = (fullCut T C).submatrix r c := by
    ext x y
    simp only [fullCut,Matrix.of_apply,Matrix.submatrix_apply,flatten]
    congr 1
    funext i
    by_cases hi : i ∈ C <;> simp [patch,hi,r,c,joinCells]
  rw [cutRank,h]
  exact Matrix.rank_submatrix_le ..

/-- Exchanging the two C-parts does not change the product of two entries. -/
theorem rank_one_exchange (hc : cutRank T C ≤ 1) (x y : Coord n) :
    T x * T y = T (patch C x y) * T (patch C y x) := by
  have h := rank_one_minor ((fullCut_rank T C x).trans_le hc) x y x y
  have e (z : Coord n) : patch C z z = z := by funext i; simp [patch]
  simpa only [fullCut,Matrix.of_apply,e] using h

omit [Fintype I] [DecidableEq I] in
theorem ne_zero_of_entry (h : T a ≠ 0) : T ≠ 0 := fun e => h (congrFun e a)

private theorem product_step (ha : T a ≠ 0) (hc : cutRank T C ≤ 1)
    (hd : Disjoint C D) (x : Coord n) :
    axisFactor T a (C ∪ D) x / T a = (axisFactor T a C x / T a) * (axisFactor T a D x / T a) := by
  have h := rank_one_exchange hc (patch (C ∪ D) x a) a
  have e : patch C (patch (C ∪ D) x a) a = patch C x a := by
    funext i
    by_cases hi : i ∈ C <;> simp [patch,hi]
  have f : patch C a (patch (C ∪ D) x a) = patch D x a := by
    funext i
    by_cases hi : i ∈ C
    · simp [patch,hi,Finset.disjoint_left.mp hd hi]
    · simp [patch,hi]
  rw [e,f] at h
  unfold axisFactor
  rw [div_mul_div_comm, ← h]
  exact (mul_div_mul_right _ _ ha).symm

/-- Every component factor is obtained by a coordinate restriction.
This identity includes empty axis sets and singleton classes. -/
theorem components_product [Infinite K] (ha : T a ≠ 0) (x : Coord n) :
    T x = T a * ∏ C ∈ components T, axisFactor T a C x / T a := by
  have aux (P : Finset (Finset I)) (hp : P ⊆ components T) :
      axisFactor T a (P.biUnion id) x / T a = ∏ C ∈ P, axisFactor T a C x / T a := by
    induction P using Finset.induction_on with
    | empty =>
      have e : patch ∅ x a = a := by funext i; simp [patch]
      simp [axisFactor,e,div_self ha]
    | @insert C P hn ih =>
      obtain ⟨hc,hp⟩ := Finset.insert_subset_iff.mp hp
      rw [Finset.biUnion_insert,id_eq,Finset.prod_insert hn,
        product_step ha (component_rank (ne_zero_of_entry ha) hc).le
          (component_disjoint_union hc hp hn),ih hp]
  have e : patch Finset.univ x a = x := by funext i; simp [patch]
  rw [← aux _ (Finset.Subset.refl _),components_cover,axisFactor,e,mul_div_cancel₀ _ ha]

end TTOrder
