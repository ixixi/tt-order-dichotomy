module

public import TTOrder.Algebra.Product.Blocks

/-! The rank cube, pivot and strict increase on splitting a selected
component all follow from the original witness. -/

@[expose] public section
namespace TTOrder.Product

variable {I K : Type} [Fintype I] [DecidableEq I] [Field K] {n : I → ℕ}
  {T : Tensor K n} {L R S B Y : Finset I}

/-- An ordinary rank witness at the good cut S. -/
structure Witness (T : Tensor K n) (L R S : Finset I) : Prop where
  left : L ⊆ S
  right : Disjoint S R
  rank : cutRank T S = partialRank T L R
  good : cutRank T S ≤ 4

noncomputable abbrev test (T : Tensor K n) := capTest (partialRank T) 4
noncomputable abbrev family (T : Tensor K n) (L R S : Finset I) := blocks (test T) L R S
noncomputable abbrev outer (T : Tensor K n) (L R S : Finset I) := core (test T) L R S

namespace Witness
variable [Infinite K] (hw : Witness T L R S)

include hw

theorem follows_iff_rank (Y : Finset I) :
    Follows (test T) L R Y ↔ L ⊆ Y ∧ Disjoint Y R ∧ cutRank T Y = cutRank T S := by
  rw [follows_iff (SoundTests.cap (partialRank_sound T) 4) (LocalGain.cap (gain_local T) 4),
    capped_equality (hw.rank ▸ hw.good : partialRank T L R ≤ 4),hw.rank]

theorem follows : Follows (test T) L R S :=
  (hw.follows_iff_rank _).mpr ⟨hw.left,hw.right,rfl⟩

theorem cube {F : Finset (Finset I)} (hf : F ⊆ family T L R S) :
    let X := outer T L R S ∪ F.biUnion id
    L ⊆ X ∧ Disjoint X R ∧ cutRank T X = cutRank T S :=
  (hw.follows_iff_rank _).mp (cube_follows hw.follows hf)

theorem bottom :
    L ⊆ outer T L R S ∧ Disjoint (outer T L R S) R ∧ cutRank T (outer T L R S) = cutRank T S := by
  simpa using hw.cube (Finset.empty_subset _)

theorem partial_eq : partialRank T (outer T L R S) Sᶜ = cutRank T S := by
  refine le_antisymm (partialRank_sound T core_subset disjoint_compl_right) ?_
  rw [hw.rank]
  exact partialRank_mono T (disjoint_compl_right.mono_left core_subset) hw.bottom.1
    (fun i hi => Finset.mem_compl.mpr (Finset.disjoint_right.mp hw.right hi))

theorem pivot : Nonempty (Pivot T (outer T L R S) Sᶜ (cutRank T S)) :=
  pivot_of_partial (disjoint_compl_right.mono_left core_subset) hw.partial_eq

theorem tight (hb : B ∈ family T L R S) :
    Tight T (outer T L R S) Sᶜ (cutRank T S) B := by
  refine ⟨core_disjoint hb, disjoint_compl_right.mono_left (block_subset hw.follows hb), ?_⟩
  simpa using (hw.cube (Finset.singleton_subset_iff.mpr hb)).2.2.le

/-- The rank cannot stay at k: a cut of rank k would satisfy every
implication, forcing the rest of B to the same side as its first axis. -/
theorem strict (hb : B ∈ family T L R S) (hi : (B ∩ Y).Nonempty) (hn : ¬ B ⊆ Y) :
    cutRank T S < cutRank T (outer T L R S ∪ (B ∩ Y)) := by
  let X := outer T L R S ∪ (B ∩ Y)
  have hsub : X ⊆ S := Finset.union_subset core_subset
    (Finset.inter_subset_left.trans (block_subset hw.follows hb))
  have hl : L ⊆ X := hw.bottom.1.trans Finset.subset_union_left
  have hr := hw.right.mono_left hsub
  have hle : cutRank T S ≤ cutRank T X := hw.rank.trans_le (partialRank_sound T hl hr)
  refine lt_of_le_of_ne hle ?_
  intro he
  have hf := (hw.follows_iff_rank X).mpr ⟨hl,hr,he.symm⟩
  have hib : (B ∩ X).Nonempty := by
    obtain ⟨i,hi⟩ := hi
    exact ⟨i,Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hi).1,Finset.mem_union_right _ hi⟩⟩
  have hs := closed_block hf hb hib
  apply hn
  intro i hii
  exact (Finset.mem_inter.mp ((Finset.mem_union.mp (hs hii)).resolve_left
    (Finset.disjoint_right.mp (core_disjoint hb) hii))).2

theorem dimension (p : Pivot T (outer T L R S) Sᶜ (cutRank T S))
    (single : ∀ i j, SameComponent T i j) (many : 2 ≤ (family T L R S).card)
    (hb : B ∈ family T L R S) : 2 ≤ Module.finrank K (p.V B) := by
  obtain ⟨E,he,hne⟩ := Finset.exists_mem_ne many B
  obtain ⟨i,hi⟩ := block_nonempty hb
  obtain ⟨j,hj⟩ := block_nonempty he
  have hj' := Finset.disjoint_left.mp (blocks_disjoint he hb hne) hj
  have h : 2 ≤ cutRank T B :=
    ((single i j).resolve_left (fun e => hj' (e ▸ hi))).trans
      (partialRank_sound T (Finset.singleton_subset_iff.mpr hi)
        (Finset.disjoint_singleton_right.mpr hj'))
  exact h.trans (p.block_rank hw.bottom.2.2.le (cutRank_compl T S).le (hw.tight hb))

theorem representation (p : Pivot T (outer T L R S) Sᶜ (cutRank T S))
    (xs : List (Finset I)) (hn : xs.Nodup) (he : xs.toFinset = family T L R S)
    (z : Covectors K n) :
    p.A z = p.U * (xs.map (fun B => p.factor B z)).prod * p.W := by
  have hm (B : Finset I) : B ∈ xs ↔ B ∈ family T L R S := by rw [← he,List.mem_toFinset]
  refine p.representation hw.bottom.2.2.le (cutRank_compl T S).le xs
    (fun B hb => hw.tight ((hm B).mp hb)) ?_ ?_ z
  · exact hn.pairwise_of_forall_ne fun B hb E he =>
      blocks_disjoint ((hm B).mp hb) ((hm E).mp he)
  · intro i hi hj
    obtain ⟨B,hb,hi'⟩ := blocks_cover _ _ _ _ i hi hj
    exact ⟨B,(hm B).mpr hb,hi'⟩

end Witness
end TTOrder.Product
