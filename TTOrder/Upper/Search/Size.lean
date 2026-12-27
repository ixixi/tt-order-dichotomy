module

public import TTOrder.Upper.Search.Closure
public import TTOrder.Upper.Search.Tensor

/-! Nonbranching steps contribute at most one child apiece. Extra
children throughout the exploration are charged to branching targets. -/

@[expose] public section
namespace TTOrder.Search

open Finset

variable {I : Type} [Fintype I] [DecidableEq I] {a : Finset I → Node I}
  {r : Finset I → ℕ} {J G : Finset I}

def forks (a : Finset I → Node I) (G : Finset I) :=
  (reached a G G.card).filter (fun S => 1 < (a S).children.card)

namespace Schedule

variable (h : Schedule r J G a)
include h

theorem one_layer {t : ℕ} (ht : t ≤ G.card) :
    (reached a G (t+1)).card ≤ (reached a G t).card +
      (1 + (forks a G).card * Fintype.card I) := by
  let X := reached a G t
  let B := forks a G
  let d := Fintype.card I
  rw [reached]
  have hk (S) (hs : S ∈ X) :
      (a S).children.card ≤ 1 + (if S ∈ B then d else 0) := by
    split
    · have hle : (a S).children.card ≤ d := (h.valid hs).few
      omega
    · rename_i hn
      have hm := reached_mono a G ht hs
      exact le_of_not_gt fun hg => hn (mem_filter.mpr ⟨hm,hg⟩)
  have hv : (X.filter (fun S => S ∈ B)).card ≤ B.card :=
    card_le_card fun _ hx => (mem_filter.mp hx).2
  have hh : ∑ S ∈ X, (a S).children.card ≤ X.card + B.card * d := by
    apply (sum_le_sum hk).trans
    rw [sum_add_distrib, sum_const,smul_eq_mul,mul_one,← sum_filter,sum_const,smul_eq_mul]
    exact Nat.add_le_add_left (Nat.mul_le_mul_right _ hv) _
  apply (card_insert_le _ _).trans
  exact (Nat.add_le_add_right (card_biUnion_le.trans hh) 1).trans_eq
    (by rw [add_assoc,add_comm (B.card * d) 1])

theorem iter_bound (t : ℕ) (ht : t ≤ G.card) :
    (reached a G t).card ≤ 1 + t * (1 + (forks a G).card * Fintype.card I) := by
  induction t with
  | zero => simp [reached]
  | succ t ih =>
    apply (h.one_layer (Nat.le_of_succ_le ht)).trans
    rw [Nat.succ_mul,← add_assoc 1 (t * _) _]
    exact Nat.add_le_add_right (ih (Nat.le_of_succ_le ht)) _

theorem nodes :
    (reached a G G.card).card ≤ 1 + G.card * (1 + (forks a G).card * Fintype.card I) :=
  h.iter_bound _ le_rfl

end Schedule

variable {K : Type} [Field K] [Infinite K] {n : I → ℕ} {T : Tensor K n}

theorem tensor_schedule (ht : T ≠ 0) (single : ∀ i j, SameComponent T i j)
    (hj : J ⊆ G) {m : ℕ} (hm : 4 ≤ partialRank T J Gᶜ + m) :
    ∃ a : Finset I → Node I, Schedule (cutRank T) J G a ∧
      (forks a G).card ≤ (Fintype.card I + 1) ^ (m + m + 176) := by
  have aux (S : Finset I) : ∃ x : Node I, J ⊆ S → S ⊆ G →
      Valid (cutRank T) J S x ∧ (1 < x.children.card → Key T J Gᶜ S m) := by
    by_cases h : J ⊆ S ∧ S ⊆ G
    · obtain ⟨x,hx⟩ := local_rule ht single h.1 (disjoint_compl_right.mono_left h.2) hm
      exact ⟨x,fun _ _ => hx⟩
    exact ⟨stop I,fun hj hs => (h ⟨hj,hs⟩).elim⟩
  choose a ha using aux
  have h : Schedule (cutRank T) J G a := ⟨hj,fun S h₁ h₂ => (ha S h₁ h₂).1⟩
  refine ⟨a,h,key_bound T J Gᶜ m _ ?_⟩
  intro S hs
  obtain ⟨hm,hg⟩ := mem_filter.mp hs
  obtain ⟨h₁,h₂⟩ := h.inside hm
  exact (ha S h₁ h₂).2 hg

end TTOrder.Search
