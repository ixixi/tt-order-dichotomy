module

public import TTOrder.Algebra.Module.Lift

/-! Whole-block absorption at a frozen group only requires spanning
on that side. With both groups present, the column-space model is
literally the same for all three placements. -/

@[expose] public section
namespace TTOrder

open Submodule Module

namespace Frozen

variable {K A X Y L R Z : Type} [Field K] [CommRing A] [Algebra K A]
  {p : L → A} {q : R → A}

/-- A block with coefficients in A can be multiplied into a frozen group.
Mere commutation with A would not suffice to define this family. -/
def absorb (p : L → A) (F : Z → A) (i : L × Z) := p i.1 * F i.2

theorem absorb_span (hp : span K (Set.range p) = ⊤) {F : Z → A}
    {z : Z} (hz : F z = 1) : span K (Set.range (absorb p F)) = ⊤ := by
  apply top_unique
  rw [← hp]
  apply span_mono
  rintro _ ⟨l,rfl⟩
  exact ⟨(l,z),by simp [absorb,hz]⟩

private noncomputable def rowMap (f : X → Y → Dual K A) (q : R → A) (a : A) (x : X) :
    A →ₗ[K] (R × Y → K) :=
  LinearMap.pi fun j => dualRegularAction (a * q j.1) (f x j.2)

private theorem rowMap_apply (f : X → Y → Dual K A) (p : L → A) (q : R → A)
    (a : A) (x : X) (l : L) :
    rowMap f q a x (p l) = (matrix f p q a).row (l,x) := by
  funext j
  change f x j.2 (a * q j.1 * p l) = f x j.2 (p l * a * q j.1)
  rw [mul_comm _ (p l),mul_assoc]

private theorem enlarge_rows (f : X → Y → Dual K A) (hp : span K (Set.range p) = ⊤)
    (s : Z → A) (q : R → A) (a : A) :
    span K (Set.range (matrix f s q a).row) ≤ span K (Set.range (matrix f p q a).row) := by
  apply span_le.mpr
  rintro _ ⟨⟨z,x⟩,rfl⟩
  rw [← rowMap_apply]
  let W := span K (Set.range (matrix f p q a).row)
  change s z ∈ W.comap (rowMap f q a x)
  have h : span K (Set.range p) ≤ W.comap (rowMap f q a x) := by
    apply span_le.mpr
    rintro _ ⟨l,rfl⟩
    apply Submodule.mem_comap.mpr
    rw [rowMap_apply]
    exact subset_span (Set.mem_range_self _)
  rw [hp] at h
  exact h mem_top

theorem absorb_left [Fintype L] [Fintype X] [Fintype R] [Fintype Y] [Fintype Z]
    (f : X → Y → Dual K A) (hp : span K (Set.range p) = ⊤) (q : R → A)
    {F : Z → A} {z : Z} (hz : F z = 1) (a : A) :
    (matrix f (absorb p F) q a).rank = (matrix f p q a).rank := by
  have he := le_antisymm (enlarge_rows f hp (absorb p F) q a)
    (enlarge_rows f (absorb_span hp hz) p q a)
  rw [← Matrix.finrank_span_range_row,he,Matrix.finrank_span_range_row]

theorem matrix_swap (f : X → Y → Dual K A) (p : L → A) (q : R → A) (a : A) :
    (matrix f p q a).transpose = matrix (fun y x => f x y) q p a := by
  ext i j
  simp only [matrix,Matrix.transpose_apply,Matrix.of_apply]
  congr 1
  ac_rfl

theorem absorb_right [Fintype L] [Fintype X] [Fintype R] [Fintype Y] [Fintype Z]
    (f : X → Y → Dual K A) (p : L → A) (hq : span K (Set.range q) = ⊤)
    {F : Z → A} {z : Z} (hz : F z = 1) (a : A) :
    (matrix f p (absorb q F) a).rank = (matrix f p q a).rank := by
  rw [← Matrix.rank_transpose, matrix_swap, absorb_left _ hq _ hz,
    ← matrix_swap,Matrix.rank_transpose]

end Frozen

open Frozen

/-- The two enlarged cuts have the original rank, and the same faithful
action on the original column-space model works at both enlarged cuts.
The eligible block F is valued in the frozen algebra. -/
theorem eligible_absorb {K A X Y L R Z : Type} [Field K] [CommRing A] [Algebra K A]
    [Fintype L] [Fintype X] [Fintype R] [Fintype Y] [Fintype Z]
    {f : X → Y → Dual K A} (hs : Separates f) {p : L → A} {q : R → A}
    (hp : span K (Set.range p) = ⊤) (hq : span K (Set.range q) = ⊤)
    {F : Z → A} {z : Z} (hz : F z = 1) :
    (matrix f (absorb p F) q 1).rank = (matrix f p q 1).rank ∧
    (matrix f p (absorb q F) 1).rank = (matrix f p q 1).rank ∧
    Function.Injective (action f) ∧
    Function.Injective (read f (absorb p F)) ∧
    span K (Set.range (inputs f (absorb q F))) = ⊤ ∧
    ∀ a, (∀ i j, matrix f (absorb p F) q a i j =
      read f (absorb p F) (action f a (inputs f q j)) i) ∧
      (∀ i j, matrix f p (absorb q F) a i j =
      read f p (action f a (inputs f (absorb q F) j)) i) :=
  ⟨absorb_left f hp q hz 1,absorb_right f p hq hz 1,action_faithful hs,
    read_injective f (absorb_span hp hz),inputs_span f (absorb_span hq hz),
    fun a => ⟨matrix_apply _ _ _ a,matrix_apply _ _ _ a⟩⟩

end TTOrder
