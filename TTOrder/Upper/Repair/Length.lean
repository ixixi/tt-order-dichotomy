module

public import TTOrder.Upper.Repair.Trials

/-! Bound even the unsuccessful trials. Redundant labels may retain a
short word. Every resulting word will be checked as a walk. -/

@[expose] public section
namespace TTOrder

open Finset

variable {I : Type} [Fintype I] [DecidableEq I] {w : List I} {b : ℕ}
  {J S : Finset I} {r : Finset I → ℕ}

omit [Fintype I] in
theorem Walk.length (h : Walk r b J S w) : w.length = (S \ J).card :=
  (List.toFinset_card_of_nodup h.2.1).symm.trans (congrArg Finset.card h.2.2.1)

theorem Walk.length_bound (h : Walk r b J S w) : w.length ≤ Fintype.card I :=
  h.length.trans_le (card_le_univ _)

namespace Repair

open Module Product Selection

variable {K : Type} [Field K] {n : I → ℕ} {T : Tensor K n} {L R : Finset I}
  {F : Finset (Finset I)} {p : Pivot T (outer T L R S) Sᶜ (cutRank T S)}
  {A : Subalgebra K (Matrix (Fin (cutRank T S)) (Fin (cutRank T S)) K)}
  (hf : UniformFamily p.V (family T L R S) F A)

def Short (orders : Finset I → Kind K A → List I) : Prop :=
  Stored hf orders ∧ ∀ B ∈ F, ∀ τ, (orders B τ).length ≤ Fintype.card I

/-- A length check suffices even for labels which denote redundant types. -/
theorem shorten {orders : Finset I → Kind K A → List I} (h : Stored hf orders) :
    Short hf (fun B τ => if (orders B τ).length ≤ Fintype.card I then orders B τ else []) := by
  constructor
  · intro B hb τ hi
    have h' := h B hb τ hi
    simpa only [ite_eq_left (Walk.length_bound h')] using h'
  · intro B _ τ
    dsimp only
    split
    · assumption
    · simp

theorem short_exists : ∃ orders, Short hf orders := by
  obtain ⟨_,h⟩ := stored_exists hf
  exact ⟨_,shorten hf h⟩

theorem trials_length {Y : Finset (Kind K A)} (hy : Covers hf Y)
    {orders : Finset I → Kind K A → List I} (ho : Short hf orders)
    {Z : Finset I} (hz : Z ∈ F) (hw : w.length ≤ Fintype.card I) {v : List I}
    (hv : v ∈ trials hf hy orders Z w) : v.length ≤ 3 * Fintype.card I := by
  obtain ⟨⟨⟨B,τ⟩,t⟩,he,rfl⟩ := mem_image.mp hv
  obtain ⟨ht,_⟩ := mem_product.mp he
  obtain ⟨hb,_⟩ := mem_product.mp ht
  have h₁ := ho.2 B hb τ
  have h₂ := ho.2 Z hz τ
  have h₃ := List.length_filter_le (fun i => decide (i ∉ B)) (w.take t)
  have h₄ := List.length_filter_le (fun i => decide (i ∉ B)) (w.drop t)
  simp only [skip,spliceOrder,List.length_append,List.length_drop,List.length_take] at *
  omega

end Repair
end TTOrder
