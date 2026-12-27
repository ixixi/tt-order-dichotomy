module

public import TTOrder.Algebra.Product.Dimension

/-! The matrix indexed by the two parts of a block and the two pivot
indices. The outer axes and the remaining blocks can be removed without
changing the rank of this opening. -/

@[expose] public section
namespace TTOrder.Product

open Matrix

variable {I K : Type} [Fintype I] [DecidableEq I] [Field K] {n : I → ℕ}
  {T : Tensor K n} {C D B S Q : Finset I} {k : ℕ}

section

variable {X Y A E : Type} [Fintype Y] [Fintype A] [Fintype E]

/-- A separate row and column weighting of each block cannot raise rank. -/
private theorem select_blocks (H : A → E → Matrix (Fin k) (Fin k) K)
    (M : Matrix X Y K) (a : X → A) (b : Y → E)
    (u : X → Fin k → K) (v : Y → Fin k → K)
    (he : ∀ x y, M x y = ∑ j, (∑ i, u x i * H (a x) (b y) i j) * v y j) :
    M.rank ≤ (Matrix.of fun (x : A × Fin k) (y : E × Fin k) =>
      H x.1 y.1 x.2 y.2).rank := by
  classical
  let L := Matrix.of fun x (i : A × Fin k) => if i.1 = a x then u x i.2 else 0
  let R := Matrix.of fun (j : E × Fin k) y => if j.1 = b y then v y j.2 else 0
  let N := Matrix.of fun (x : A × Fin k) (y : E × Fin k) => H x.1 y.1 x.2 y.2
  have h : M = L * N * R := by
    ext x y
    rw [he]
    simp [Matrix.mul_apply,Fintype.sum_prod_type,L,N,R,ite_mul,mul_ite,Finset.sum_ite_irrel]
  rw [h]
  exact (rank_mul_le_left ..).trans (rank_mul_le_right ..)

end

namespace Pivot

variable (p : Pivot T C D k)

noncomputable def entry (B Q : Finset I) (x : Cells n Q) (y : Cells n (B \ Q)) :=
  p.F (weight Q x (weight (B \ Q) y p.base))

noncomputable def opening (B Q : Finset I) :=
  Matrix.of fun (x : Cells n Q × Fin k) (y : Cells n (B \ Q) × Fin k) =>
    p.entry B Q x.1 y.1 x.2 y.2

theorem entry_splice (hq : Q ⊆ B) (x : Cells n Q) (y : Cells n (B \ Q)) :
    p.entry B Q x y =
      p.factor B (splice Q (weight Q x p.base) (weight (B \ Q) y p.base)) := by
  apply p.congr_F
  intro i _ _
  funext v
  by_cases hi : i ∈ Q
  · simp [splice,weight,hi,hq hi]
  · by_cases hj : i ∈ B <;> simp [splice,weight,hi,hj]

/-- Restore every row and column of the original cut by taking linear
combinations in the two pivot indices. -/
theorem cut_le_opening (hc : cutRank T C ≤ k) (hd : cutRank T D ≤ k)
    (hb : Tight T C D k B) (hq : Q ⊆ B) :
    cutRank T (C ∪ Q) ≤ (p.opening B Q).rank := by
  apply cut_of_full
  let a (x : Coord n) : Cells n Q := fun i => x i
  let b (y : Coord n) : Cells n (B \ Q) := fun i => y i
  let u (x : Coord n) := p.U (fun i => x i)
  let v (y : Coord n) := fun j => p.outside B y j (fun i => y i)
  refine select_blocks (p.entry B Q) _ a b u v ?_
  intro x y
  have he : p.factor B (point K (patch (C ∪ Q) x y)) = p.entry B Q (a x) (b y) := by
    rw [p.entry_splice hq]
    apply p.congr_factor
    intro i hi
    funext w
    by_cases hj : i ∈ Q <;>
      simp [point,patch,splice,weight,hj,hi,Finset.disjoint_right.mp hb.left hi,a,b]
  have hC : (fun i : {i // i ∈ C} => patch (C ∪ Q) x y i) = fun i : {i // i ∈ C} => x i := by
    funext i
    simp [patch,i.property]
  rw [fullCut, Matrix.of_apply, p.tensor_patch hc hd hb (Finset.union_subset_union (Finset.Subset.refl _) hq)
    (Finset.disjoint_union_left.mpr ⟨p.disj,hb.right.mono_left hq⟩), he,hC]
  rfl

/-- Rows on the left and columns on the right may use different product
covectors. This bound applies to any such separate selections. -/
theorem sampled_rank {X Y : Type} [Fintype Y] (hl : C ⊆ S) (hr : Disjoint S D)
    (z : X → Covectors K n) (w : Y → Covectors K n) (f : X → Fin k) (g : Y → Fin k) :
    (Matrix.of fun x y => p.F (splice S (z x) (w y)) (f x) (g y)).rank ≤ cutRank T S := by
  let L := Matrix.of fun x => leftWeights S C (z x) (p.a (f x))
  let R := Matrix.of fun v y =>
    ((rightWeights S D (w y)).submatrix id p.b * p.minor⁻¹) v (g y)
  have he : (Matrix.of fun x y => p.F (splice S (z x) (w y)) (f x) (g y)) =
      L * (flatten T S * R) := by
    ext x y
    rw [of_apply, F, p.split_eval hl hr,
      submatrix_mul _ _ _ id _ Function.bijective_id,
      submatrix_mul _ _ _ id _ Function.bijective_id,
      submatrix_id_id, Matrix.mul_assoc, Matrix.mul_assoc]
    rfl
  rw [he]
  exact (rank_mul_le_right ..).trans (rank_mul_le_left ..)

theorem opening_le_cut (hb : Tight T C D k B) (hq : Q ⊆ B) :
    (p.opening B Q).rank ≤ cutRank T (C ∪ Q) := by
  let z (x : Cells n Q × Fin k) := weight Q x.1 p.base
  let w (y : Cells n (B \ Q) × Fin k) := weight (B \ Q) y.1 p.base
  have he : p.opening B Q =
      Matrix.of fun x y => p.F (splice (C ∪ Q) (z x) (w y)) x.2 y.2 := by
    ext x y
    have h : weight Q x.1 (weight (B \ Q) y.1 p.base) = splice (C ∪ Q) (z x) (w y) := by
      funext i v
      by_cases hi : i ∈ Q
      · simp [splice,z,weight,hi]
      · by_cases hj : i ∈ C
        · simp [splice,z,weight,hi,hj,Finset.disjoint_left.mp hb.left hj]
        · simp [splice,w,weight,hi,hj]
    simp only [opening,entry,of_apply,h]
  rw [he]
  exact p.sampled_rank Finset.subset_union_left
    (Finset.disjoint_union_left.mpr ⟨p.disj,hb.right.mono_left hq⟩) z w Prod.snd Prod.snd

theorem opening_rank (hc : cutRank T C ≤ k) (hd : cutRank T D ≤ k)
    (hb : Tight T C D k B) (hq : Q ⊆ B) :
    (p.opening B Q).rank = cutRank T (C ∪ Q) :=
  le_antisymm (p.opening_le_cut hb hq) (p.cut_le_opening hc hd hb hq)

end Pivot
end TTOrder.Product
