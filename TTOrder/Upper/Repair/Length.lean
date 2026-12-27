module

public import TTOrder.Upper.Repair.Trials

/-! Bound even the unsuccessful trials. Empty entries are used for
inapplicable tests. Every resulting word will be checked as a walk. -/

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

def Clean (orders : Finset I → Kind K A → List I) : Prop :=
  Stored hf orders ∧ ∀ B τ, ¬ Viable hf B τ → orders B τ = []

theorem clean_exists : ∃ orders, Clean hf orders := by
  classical
  obtain ⟨orders,h⟩ := stored_exists hf
  refine ⟨fun B τ => if Viable hf B τ then orders B τ else [],?_,?_⟩
  · intro B hb τ hi
    simp only [ite_eq_left hi]
    exact h B hb τ hi
  · intro B τ hi
    simp only [ite_eq_right hi]

theorem clean_length {orders : Finset I → Kind K A → List I} (ho : Clean hf orders)
    {B : Finset I} (hb : B ∈ F) (τ : Kind K A) :
    (orders B τ).length ≤ Fintype.card I := by
  by_cases ht : Viable hf B τ
  · exact Walk.length_bound (ho.1 B hb τ ht)
  · rw [ho.2 B τ ht]
    simp

theorem trials_length {Y : Finset (Kind K A)} (hy : Covers hf Y)
    {orders : Finset I → Kind K A → List I} (ho : Clean hf orders)
    {Z : Finset I} (hz : Z ∈ F) (hw : w.length ≤ Fintype.card I) {v : List I}
    (hv : v ∈ trials hf hy orders Z w) : v.length ≤ 3 * Fintype.card I := by
  obtain ⟨⟨⟨B,τ⟩,t⟩,he,rfl⟩ := mem_image.mp hv
  obtain ⟨ht,_⟩ := mem_product.mp he
  obtain ⟨hb,_⟩ := mem_product.mp ht
  have h₁ := clean_length hf ho (B := B) hb τ
  have h₂ := clean_length hf ho hz τ
  have h₃ := List.length_filter_le (fun i => decide (i ∉ B)) (w.take t)
  have h₄ := List.length_filter_le (fun i => decide (i ∉ B)) (w.drop t)
  simp only [skip,spliceOrder,List.length_append,List.length_drop,List.length_take] at *
  omega

end Repair
end TTOrder
