module

public import TTOrder.Algebra.Extract
public import TTOrder.Algebra.Product.Split

/-! Frozen groups use the given coordinate coefficients. The span is
taken after multiplication. No claim that every algebra element itself
is a single product of coefficients is needed. -/

@[expose] public section
namespace TTOrder

open Module Submodule

variable {I K R : Type} [Field K] [Ring R] [Algebra K R] {B : I → Type}

/-- A product of coefficient spaces is spanned by the actual coordinate
products. Distinct indices can have identical spaces. -/
theorem productSpan_coordinates (V : I → Submodule K R) (c : ∀ i, B i → R)
    (base : ∀ i, B i) {xs : List I} (hd : xs.Nodup)
    (hs : ∀ i ∈ xs, V i = span K (Set.range (c i))) :
    productSpan V xs =
      span K (Set.range fun x : ∀ i, B i => (xs.map fun i => c i (x i)).prod) := by
  classical
  induction xs with
  | nil =>
    rw [productSpan_nil,one_eq_span]
    congr 1
    ext r
    exact ⟨fun e => ⟨base,by simpa using (Set.mem_singleton_iff.mp e).symm⟩,
      fun ⟨x,h⟩ => by simpa using h.symm⟩
  | cons i xs ih =>
    obtain ⟨hi,hn⟩ := List.nodup_cons.mp hd
    rw [productSpan_cons,hs _ List.mem_cons_self,ih hn (fun j hj =>
      hs _ (List.mem_cons_of_mem _ hj)),span_mul_span]
    congr 1
    ext r
    rw [Set.mem_mul]
    constructor
    · rintro ⟨_,⟨a,rfl⟩,_,⟨x,rfl⟩,rfl⟩
      refine ⟨Function.update x i a,?_⟩
      simp only [List.map_cons,Function.update_self,List.prod_cons]
      congr 2
      exact List.map_congr_left fun j hj => by
        rw [Function.update_of_ne (show j ≠ i by rintro rfl; contradiction)]
    · rintro ⟨x,rfl⟩
      exact ⟨_,⟨x i,rfl⟩,_,⟨x,rfl⟩,rfl⟩

namespace UniformFamily

variable {V : I → Submodule K R} {F J : Finset I} {S : Subalgebra K R}

/-- Use the commutative ring structure only on the selected subalgebra. -/
abbrev commRing (h : UniformFamily V F J S) : CommRing S :=
  { (inferInstance : Ring S) with
    mul_comm := fun a b => Subtype.ext (h.comm _ a.property _ b.property).eq }

/-- Multiplication on a frozen group gives a spanning family in the
subalgebra, with a specified value at every tuple of coordinate indices. -/
theorem frozen_span (h : UniformFamily V F J S)
    (c : ∀ i, B i → R) (base : ∀ i, B i) {xs : List I}
    (hd : xs.Nodup) (hj : ∀ i ∈ xs, i ∈ J)
    (hn : xs.length = spanningSize (finrank K S))
    (hs : ∀ i ∈ xs, V i = span K (Set.range (c i))) :
    ∃ p : (∀ i, B i) → S, span K (Set.range p) = ⊤ ∧
      ∀ x, (p x).val = (xs.map fun i => c i (x i)).prod := by
  let g (x : ∀ i, B i) := (xs.map fun i => c i (x i)).prod
  have he : span K (Set.range g) = S.toSubmodule :=
    (productSpan_coordinates V c base hd hs).symm.trans (h.full xs hd hj hn)
  let p (x : ∀ i, B i) : S :=
    ⟨g x,S.mem_toSubmodule.mp (he ▸ subset_span (Set.mem_range_self x))⟩
  refine ⟨p,?_,fun x => rfl⟩
  apply Submodule.map_injective_of_injective S.toSubmodule.subtype_injective
  rw [Submodule.map_span,← Set.range_comp,Submodule.map_top,Submodule.range_subtype]
  exact he

end UniformFamily

namespace Product.Pivot

variable [Fintype I] [DecidableEq I] {n : I → ℕ} {T : Tensor K n}
  {C D : Finset I} {k : ℕ} (p : Pivot T C D k)
  {F J : Finset (Finset I)} {S : Subalgebra K (Matrix (Fin k) (Fin k) K)}

/-- Instantiate the frozen span with the coordinate matrices of a tensor
pivot, keeping repeated products as distinct index tuples. -/
theorem frozen_span (h : UniformFamily p.V F J S) (a : Coord n)
    {xs : List (Finset I)} (hd : xs.Nodup) (hj : ∀ B ∈ xs, B ∈ J)
    (hn : xs.length = spanningSize (finrank K S))
    (ht : ∀ B ∈ xs, Tight T C D k B) :
    ∃ g : (∀ B, Cells n B) → S, span K (Set.range g) = ⊤ ∧
      ∀ x, (g x).val = (xs.map fun B => p.coefficient B (x B)).prod :=
  h.frozen_span p.coefficient (fun _ i => a i) hd hj hn
    (fun B hb => p.coefficient_span (ht B hb).left (ht B hb).right)

end Product.Pivot
end TTOrder
