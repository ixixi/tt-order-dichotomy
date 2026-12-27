module

public import TTOrder.Algebra.Module.Family
public import TTOrder.Algebra.Module.Columns
public import TTOrder.Upper.Components.Factor

/-! Arbitrary splits of the two outer sets and arbitrary remaining
factors. The base specialization of the remaining factors exposes the
two full-rank outside matrices of the tensor pivot. -/

@[expose] public section
namespace TTOrder.Product.Pivot

open Module Matrix
variable {I K X Y : Type} [Fintype I] [DecidableEq I] [Field K] {n : I → ℕ}
  {T : Tensor K n} {C D : Finset I} {k : ℕ} (p : Pivot T C D k)
  {F J : Finset (Finset I)} {S : Subalgebra K (Matrix (Fin k) (Fin k) K)}

/-- Evaluate the outside matrices on opposite sides of the cut Q.
G contains all the remaining factors, which need not belong to S. -/
noncomputable def context (S : Subalgebra K (Matrix (Fin k) (Fin k) K))
    (Q : Finset I) (G : X → Y → Matrix (Fin k) (Fin k) K)
    (x : Coord n × X) (y : Coord n × Y) : Dual K S where
  toFun a := (p.U * a.val * G x.2 y.2 * p.W)
    (fun i => patch Q x.1 y.1 i) (fun i => patch Q x.1 y.1 i)
  map_add' a b := by
    simp only [Subalgebra.coe_add,Matrix.mul_add,Matrix.add_mul,Matrix.add_apply]
  map_smul' c a := by
    simp only [Subalgebra.coe_smul,Matrix.mul_smul,Matrix.smul_mul,Matrix.smul_apply]
    rfl

/-- Faithfulness follows by setting the remaining factors to their
identities, including when both outside sets cross Q. -/
theorem context_separates (S : Subalgebra K (Matrix (Fin k) (Fin k) K))
    (Q : Finset I) {G : X → Y → Matrix (Fin k) (Fin k) K} {x : X} {y : Y}
    (h : G x y = 1) (z : Coord n) :
    ∀ a b, (∀ i j, p.context S Q G i j a = p.context S Q G i j b) → a = b := by
  intro a b he
  apply Subtype.ext
  apply p.separate
  ext l r
  let w (i : I) := if hl : i ∈ C then l ⟨i,hl⟩ else if hr : i ∈ D then r ⟨i,hr⟩ else z i
  have h₁ : (fun i : {i // i ∈ C} => patch Q w w i) = l := by
    funext i
    simp [patch,w,i.property]
  have h₂ : (fun i : {i // i ∈ D} => patch Q w w i) = r := by
    funext i
    simp [patch,w,i.property,Finset.disjoint_right.mp p.disj i.property]
  have e := he (w,x) (w,y)
  change (p.U * a.val * G x y * p.W) _ _ = (p.U * b.val * G x y * p.W) _ _ at e
  rwa [h,Matrix.mul_one,Matrix.mul_one,h₁,h₂] at e

theorem context_faithful (h : UniformFamily p.V F J S)
    (Q : Finset I) {G : X → Y → Matrix (Fin k) (Fin k) K} {x : X} {y : Y}
    (hg : G x y = 1) (z : Coord n) :
    letI : CommRing S := h.commRing
    Function.Injective (Frozen.action (p.context S Q G)) := by
  let : CommRing S := h.commRing
  exact Frozen.action_faithful (p.context_separates S Q hg z)

def pick (B : Finset I) (u : Option (Cells n B)) : Covectors K n :=
  match u with
  | none => p.base
  | some x => weight B x p.base

/-- Only a selected block yields a coefficient in S. An absent coordinate
denotes the chosen base evaluation on that side. -/
noncomputable def eligible (h : UniformFamily p.V F J S)
    (Q : Finset I) {B : Finset I} (hb : B ∈ J)
    (u : Option (Cells n (B ∩ Q))) (v : Option (Cells n (B \ (B ∩ Q)))) : S :=
  ⟨p.factor B (splice Q (p.pick _ u) (p.pick _ v)),h.contains B hb (p.factor_mem _ _)⟩

theorem eligible_base (h : UniformFamily p.V F J S) (Q : Finset I)
    {B : Finset I} (hb : B ∈ J) : p.eligible h Q hb none none = 1 := by
  apply Subtype.ext
  change p.factor B (splice Q p.base p.base) = 1
  simp

theorem eligible_residual (h : UniformFamily p.V F J S) {Q B : Finset I} (hb : B ∈ J)
    (hc : cutRank T C ≤ k) (hd : cutRank T D ≤ k)
    (ht : Tight T C D k B) (hr : k < cutRank T (C ∪ (B ∩ Q))) :
    ∃ u v, p.eligible h Q hb u v ≠ p.eligible h Q hb u none * p.eligible h Q hb none v := by
  obtain ⟨x,y,he⟩ := p.residual_coordinates hc hd ht hr
  refine ⟨some x,some y,fun e => he (sub_eq_zero.mpr ?_)⟩
  exact congrArg Subtype.val e

end TTOrder.Product.Pivot
