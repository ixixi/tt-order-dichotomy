module

public import TTOrder.Cost.Prepare.Grow

/-! Reflexive transitive closure by repeated union of outgoing rows.
Unless the current set is closed, its cardinality strictly increases. -/

@[expose] public section
namespace TTOrder.Prepare
open Finset Relation

variable {I : Type} [DecidableEq I] (g : I → Finset I) (i : I)

def advance (s : Finset I) := s ∪ s.biUnion g

def visit : ℕ → Finset I × ℕ
  | 0 => ({i},0)
  | t+1 =>
    let u := visit t
    (advance g u.1,u.2 + u.1.card)

theorem settled (t : ℕ) :
    advance g (visit g i t).1 = (visit g i t).1 ∨ t+1 ≤ (visit g i t).1.card := by
  induction t with
  | zero => exact .inr (by simp [visit])
  | succ t ih =>
    rw [visit]
    dsimp only
    rcases ih with h | h
    · exact .inl (by rw [h,h])
    by_cases he : advance g (visit g i t).1 = (visit g i t).1
    · exact .inl (by rw [he,he])
    have hs : (visit g i t).1 ⊂ advance g (visit g i t).1 :=
      Finset.ssubset_iff_subset_ne.mpr ⟨subset_union_left,Ne.symm he⟩
    exact .inr (Nat.succ_le_of_lt (h.trans_lt (card_lt_card hs)))

theorem starts (t : ℕ) : i ∈ (visit g i t).1 := by
  induction t with
  | zero => exact mem_singleton_self _
  | succ t ih => exact mem_union_left _ ih

theorem visit_path {j : I} {t : ℕ} (h : j ∈ (visit g i t).1) :
    ReflTransGen (fun a b => b ∈ g a) i j := by
  induction t generalizing j with
  | zero =>
    have he : j = i := mem_singleton.mp h
    rw [he]
  | succ t ih =>
    rcases mem_union.mp h with h|h
    · exact ih h
    obtain ⟨k,hk,hj⟩ := mem_biUnion.mp h
    exact .tail (ih hk) hj

variable [Fintype I]

def reach (g : I → Finset I) (i : I) := (visit g i (Fintype.card I)).1

theorem reach_iff {j : I} :
    j ∈ reach g i ↔ ReflTransGen (fun a b => b ∈ g a) i j := by
  have he : advance g (reach g i) = reach g i :=
    (settled g i (Fintype.card I)).resolve_right (not_le.mpr (Nat.lt_succ_of_le (card_le_univ _)))
  refine ⟨visit_path g i,?_⟩
  intro h
  induction h with
  | refl => exact starts g i _
  | tail h edge ih =>
    rw [← he]
    exact mem_union_right _ (mem_biUnion.mpr ⟨_,ih,edge⟩)

theorem visit_cost (t : ℕ) : (visit g i t).2 ≤ t * Fintype.card I := by
  induction t with
  | zero => exact Nat.zero_le _
  | succ t ih =>
    rw [visit,Nat.succ_mul]
    exact Nat.add_le_add ih (card_le_univ _)

theorem closure_cost :
    ∑ i : I, (visit g i (Fintype.card I)).2 ≤
      Fintype.card I * (Fintype.card I * Fintype.card I) := by
  simpa using Finset.sum_le_sum (s := univ) (fun i _ => visit_cost g i (Fintype.card I))

end TTOrder.Prepare
