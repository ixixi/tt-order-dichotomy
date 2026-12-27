module

public import TTOrder.Cost.Prepare.Boundary

/-! A polynomial list of candidate sides. The accepted list contains
exactly the usable interiors, once each, with a valid boundary. -/

@[expose] public section
namespace TTOrder.Prepare
open Finset High Search

structure Book (I : Type) where
  items : List (Finset I)
  left : Finset I → Finset I

variable {I K : Type} [DecidableEq I] [Fintype I] [Field K] {n : I → ℕ}
  {T : Tensor K n} {w : List I} {B : Finset I}

def candidates (w : List I) (c : Survey I) :=
  (w ×ˢ (w ×ˢ List.range (Fintype.card I+1))).map fun p =>
    threshold c p.1 p.2.1 p.2.2

def catalogue (w : List I) : Ask I (Book I) :=
  (survey w).bind fun c =>
    let l := (candidates w c).dedup
    (askAll (check w c) none l).map fun v =>
      ⟨l.filter (fun B => (v B).isSome),fun B => (v B).getD ∅⟩

def bookCalls (d a : ℕ) := surveyCalls a + (a*(a*(d+1))) * checkCalls a

theorem catalogue_cost (r : Answer I) :
    (catalogue w).tests r ≤ bookCalls (Fintype.card I) w.length := by
  rw [catalogue,Query.tests_bind,bookCalls]
  apply Nat.add_le_add (survey_cost r)
  rw [Query.tests_map]
  apply (askAll_cost _ _ _ _ (check_cost _ _)).trans
  apply Nat.mul_le_mul_right
  exact (List.dedup_sublist _).length_le.trans_eq
    (by simp [candidates,List.length_product])

def Book.Valid (T : Tensor K n) (y : Book I) :=
  y.items.Nodup ∧ y.items.toFinset = keys T ∧
    ∀ B ∈ y.items, RankBoundary T 2 B (y.left B) (y.left B ∪ B)ᶜ

variable {y : Book I}

theorem Book.Valid.mem (h : y.Valid T) : B ∈ y.items ↔ Usable T B := by
  rw [← List.mem_toFinset,h.2.1,mem_keys]

theorem Book.Valid.size (h : y.Valid T) :
    y.items.length ≤ 4 * Fintype.card I - 6 := by
  rw [← List.toFinset_card_of_nodup h.1,h.2.1]
  exact keys_bound T

variable [Infinite K]

theorem candidate_of_strong (hw : w.toFinset = univ) (hl : LinkedAt T 2)
    (h : StrongSide T 2 B) : B ∈ candidates w ((survey w).run (oracle T)) := by
  obtain ⟨i,hi⟩ := h.1
  obtain ⟨j,hj⟩ := h.2.1
  have hm (a : I) : a ∈ w := List.mem_toFinset.mp (by rw [hw]; exact mem_univ _)
  exact List.mem_map.mpr ⟨(i,j,B.card),List.mem_product.mpr ⟨hm i,List.mem_product.mpr
    ⟨hm j,List.mem_range.mpr (Nat.lt_succ_of_le (card_le_univ B))⟩⟩,
    recover_side hw hl h hi (mem_compl.mp hj)⟩

theorem catalogue_spec (hw : w.toFinset = univ) (hl : LinkedAt T 2) :
    ((catalogue w).run (oracle T)).Valid T := by
  let c := (survey w).run (oracle T)
  let l := (candidates w c).dedup
  let v := (askAll (check w c) none l).run (oracle T)
  have hs (B) (hb : B ∈ l) : v B = (check w c B).run (oracle T) :=
    askAll_eq _ _ _ _ _ hb
  have hp (B) (hb : B ∈ l.filter (fun B => (v B).isSome)) :
      StrongSide T 2 B ∧ RankBoundary T 2 B ((v B).getD ∅) ((v B).getD ∅ ∪ B)ᶜ := by
    obtain ⟨hb,he⟩ := List.mem_filter.mp hb
    obtain ⟨L,hL⟩ := Option.isSome_iff_exists.mp he
    rw [hL]
    exact check_some hw hl ((hs B hb).symm.trans hL)
  simp only [catalogue,Query.run_bind,Query.run_map,Book.Valid]
  refine ⟨(List.nodup_dedup _).filter _,?_,fun B hb => (hp B hb).2⟩
  ext B
  rw [List.mem_toFinset,mem_keys]
  constructor
  · intro hb
    exact ⟨(hp B hb).1,_,_,(hp B hb).2⟩
  · intro hb
    have hm : B ∈ l := List.mem_dedup.mpr (candidate_of_strong hw hl hb.1)
    exact List.mem_filter.mpr ⟨hm,Option.isSome_iff_ne_none.mpr
      (fun he => check_success hw hl hb ((hs B hm).symm.trans he))⟩

end TTOrder.Prepare
