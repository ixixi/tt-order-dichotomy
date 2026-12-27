module

public import TTOrder.Cost.FlatBook.Least

/-! Repeated anchored cuts enumerate candidate sides and certify their strength. -/

@[expose] public section
namespace TTOrder.FlatBook
open Queue Finset

variable {I K : Type} [DecidableEq I] [Fintype I] [Field K] {n : I → ℕ}
  {T : Tensor K n} {r : Ask} {v : View I} (h : Accurate v T r)

theorem crosses_key (v : View I) (U B : Finset I) :
    crosses (ground v) (v.key U) (v.key B) = true ↔ Prepare.crossing U B = true := by
  simp only [crosses,neg_key,Bool.and_eq_true,meets_key,Prepare.crossing,
    decide_eq_true_eq,and_assoc]

include h

theorem Accurate.side_key (i j : I) (s : ℕ) :
    side (ground v) r (v.name i) (v.name j) s =
      v.key (Prepare.threshold ((Prepare.survey v.order).run (Prepare.oracle T)) i j s) := by
  apply key_filter
  intro a
  simp only [h.cell_key,v.length,decide_eq_true_eq,Prepare.threshold,mem_filter,mem_univ,
    true_and]

theorem Accurate.candidate_key {w : Word} (hw : w ∈ candidates (ground v) r) :
    ∃ B, v.key B = w := by
  rw [candidates,List.mem_dedup,List.mem_flatMap] at hw
  obtain ⟨i,hi,hij⟩ := hw
  obtain ⟨j,hj,hu⟩ := List.mem_flatMap.mp hij
  obtain ⟨s,_,rfl⟩ := List.mem_map.mp hu
  obtain ⟨i,rfl⟩ := ground_preimage v hi
  obtain ⟨j,rfl⟩ := ground_preimage v hj
  exact ⟨_,(h.side_key i j s).symm⟩

theorem Accurate.clean_key (B : Finset I) :
    clean (ground v) r (v.key B) = true ↔
      Prepare.clean v.order ((Prepare.survey v.order).run (Prepare.oracle T)) B = true := by
  simp only [clean,all_ground,h.cell_key,Bool.not_eq_true',← Bool.not_eq_true,
    crosses_key]
  rw [Prepare.clean,List.all_eq_true]
  simp only [Bool.not_eq_true',← Bool.not_eq_true]
  constructor
  · rintro hh ⟨i,j,u⟩ _
    exact hh i j u
  · intro hh i j u
    exact hh (i,j,u) (Prepare.triples_mem i j u (v.cover i) (v.cover j) (v.cover u))

variable [Infinite K] (hl : LinkedAt T 2)
include hl

theorem Accurate.strong_candidate {B : Finset I} (hb : StrongSide T 2 B) :
    v.key B ∈ candidates (ground v) r := by
  obtain ⟨i,hi⟩ := hb.1
  obtain ⟨j,hj⟩ := hb.2.1
  rw [candidates,List.mem_dedup,List.mem_flatMap]
  refine ⟨_,ground_mem v i,List.mem_flatMap.mpr ⟨_,ground_mem v j,
    List.mem_map.mpr ⟨B.card,List.mem_range.mpr ?_,?_⟩⟩⟩
  · rw [ground_length]
    exact Nat.lt_succ_of_le (card_le_univ _)
  · rw [h.side_key,Prepare.recover_side (cover v) hl hb hi (mem_compl.mp hj)]

theorem Accurate.recognizes (B : Finset I) :
    clean (ground v) r (v.key B) = true ↔
      ∀ X, cutRank T X ≤ 2 → CutsBoth X B → ¬ CutsBoth X Bᶜ := by
  rw [h.clean_key,Prepare.detects (cover v) hl]

end TTOrder.FlatBook
