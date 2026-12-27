module

public import TTOrder.Algebra.Product.Coefficients
public import TTOrder.Upper.Components.Factor

/-! The cut separating an entire block factors through its coefficient
space. Its dimension is therefore at least two in a single component. -/

@[expose] public section
namespace TTOrder.Product

open Matrix Module

variable {I K : Type} [Fintype I] [DecidableEq I] [Field K] {n : I → ℕ}
  {T : Tensor K n} {C D B S : Finset I} {k : ℕ}

def point (K : Type) [Field K] (x : Coord n) : Covectors K n :=
  fun i v => if v = x i then 1 else 0

/-- A bound on the matrix with repeated rows and columns suffices, even
when a physical dimension is zero. -/
theorem cut_of_full {d : ℕ} (h : (fullCut T S).rank ≤ d) : cutRank T S ≤ d := by
  cases isEmpty_or_nonempty (Coord n) with
  | inl he =>
    have ht : T = 0 := funext fun x => (he.false x).elim
    rw [ht, cutRank_zero]
    exact Nat.zero_le _
  | inr hn => obtain ⟨a⟩ := hn; rwa [fullCut_rank T S a] at h

namespace Pivot

variable (p : Pivot T C D k)

noncomputable def outside (B : Finset I) (y : Coord n) :=
  p.F (splice B p.base (point K y)) * p.W

/-- Keep all the other blocks on the right. The C-axes may be split. -/
theorem tensor_patch (hc : cutRank T C ≤ k) (hd : cutRank T D ≤ k)
    (hb : Tight T C D k B) (hs : S ⊆ C ∪ B) (hsd : Disjoint S D) (x y : Coord n) :
    T (patch S x y) =
      (p.U * p.factor B (point K (patch S x y)) * p.outside B y)
        (fun i => patch S x y i) (fun i => y i) := by
  let z := point K (patch S x y)
  have he : p.F (splice B p.base z) = p.F (splice B p.base (point K y)) := by
    apply p.congr_F
    intro i hi _
    by_cases h : i ∈ B
    · simp [splice,h]
    · have hn : i ∉ S := fun ht => h ((Finset.mem_union.mp (hs ht)).resolve_left hi)
      funext v; simp [splice,h,z,point,patch,hn]
  have hf := p.isolate hb z z
  rw [splice_self,he] at hf
  have hr : (fun i : {i // i ∈ D} => patch S x y i) = fun i : {i // i ∈ D} => y i := by
    funext i
    simp [patch,Finset.disjoint_right.mp hsd i.property]
  rw [← contracted_coordinate T p.disj (patch S x y),hr]
  change p.A z _ _ = _
  rw [p.restore hc hd, hf, ← Matrix.mul_assoc, Matrix.mul_assoc (p.U * _)]
  rfl

private theorem through_space {X Y M : Type} [Fintype Y] [AddCommGroup M] [Module K M]
    [FiniteDimensional K M] (A : Matrix X Y K) (v : X → M) (f : Y → M →ₗ[K] K)
    (he : ∀ x y, A x y = f y (v x)) : A.rank ≤ finrank K M := by
  let b := Module.finBasis K M
  let P := Matrix.of fun x i => b.repr (v x) i
  let Q := Matrix.of fun i y => f y (b i)
  have h : A = P * Q := by
    ext x y
    have e := congrArg (f y) (b.sum_repr (v x))
    rw [he]
    simpa only [map_sum,map_smul,smul_eq_mul,Matrix.mul_apply,P,Q,Matrix.of_apply] using e.symm
  rw [h]
  exact (rank_mul_le_left ..).trans ((rank_le_card_width _).trans_eq (Fintype.card_fin _))

theorem block_rank (hc : cutRank T C ≤ k) (hd : cutRank T D ≤ k)
    (hb : Tight T C D k B) : cutRank T B ≤ finrank K (p.V B) := by
  let f (y : Coord n) : p.V B →ₗ[K] K :=
    { toFun := fun X => (p.U * X.val * p.outside B y) (fun i => y i) (fun i => y i)
      map_add' := by
        intro X Y
        simp only [Submodule.coe_add,Matrix.mul_add,Matrix.add_mul,Matrix.add_apply]
      map_smul' := by
        intro c X
        simp only [Submodule.coe_smul_of_tower,Matrix.mul_smul,Matrix.smul_mul,
          Matrix.smul_apply,RingHom.id_apply] }
  let v (x : Coord n) : p.V B := ⟨p.factor B (point K x),p.factor_mem _ _⟩
  apply cut_of_full
  apply through_space _ v f
  intro x y
  have he : p.factor B (point K (patch B x y)) = p.factor B (point K x) := by
    apply p.congr_factor
    intro i hi
    funext v; simp [point,patch,hi]
  have hC : (fun i : {i // i ∈ C} => patch B x y i) = fun i : {i // i ∈ C} => y i := by
    funext i
    simp [patch,Finset.disjoint_left.mp hb.left i.property]
  rw [fullCut, Matrix.of_apply, p.tensor_patch hc hd hb Finset.subset_union_right hb.right,
    he,hC]
  rfl

end Pivot
end TTOrder.Product
