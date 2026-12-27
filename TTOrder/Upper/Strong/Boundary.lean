module

public import TTOrder.Upper.Sides.Reuse
public import TTOrder.Upper.Repair.Move

/-! In algebra dimension two any one selected block spans the algebra.
Moving all the other chosen blocks to its side bounds the rank of their
union. A proper split costs an additional rank between two whole blocks. -/

@[expose] public section
namespace TTOrder.Selection

open Product Module Finset

variable {I K : Type} [Fintype I] [DecidableEq I] [Field K] [Infinite K]
  {n : I → ℕ} {T : Tensor K n} {L R S B X Y P : Finset I}
  {F U : Finset (Finset I)} {p : Pivot T (outer T L R S) Sᶜ (cutRank T S)}
  {A : Subalgebra K (Matrix (Fin (cutRank T S)) (Fin (cutRank T S)) K)}

theorem selected_rank_le (hw : Witness T L R S)
    (hf : UniformFamily p.V (family T L R S) F A) (h₂ : finrank K A = 2)
    (hb : B ∈ F) : cutRank T B ≤ 2 := by
  have e : finrank K (p.V B) ≤ finrank K A := Submodule.finrank_mono (hf.contains _ hb)
  exact (p.block_rank hw.bottom.2.2.le (cutRank_compl T S).le (hw.tight (hf.subset hb))).trans
    (e.trans_eq h₂)

theorem selected_union_rank_le (hw : Witness T L R S) (ht : T ≠ 0)
    (hf : UniformFamily p.V (family T L R S) F A) (h₂ : finrank K A = 2)
    (hu : U ⊆ F) (hne : U.Nonempty) : cutRank T (U.biUnion id) ≤ 2 := by
  obtain ⟨a,_⟩ := Function.ne_iff.mp ht
  obtain ⟨B,hb⟩ := hne
  let G := hw.selectedGroup hf (singleton_subset_iff.mpr (hu hb))
  let H := hw.selectedGroup hf ((erase_subset B U).trans hu)
  have hg : G.axes = B := by simp [G,Group.axes,Witness.selectedGroup]
  have hh : H.axes = (U.erase B).biUnion id := by simp [H,Group.axes,Witness.selectedGroup]
  have hgh : Disjoint H.axes G.axes := by
    rw [hh,hg,disjoint_biUnion_left]
    intro E he
    obtain ⟨hne,hm⟩ := mem_erase.mp he
    exact blocks_disjoint (hf.subset (hu hm)) (hf.subset (hu hb)) hne
  have hlen : G.xs.length = spanningSize (finrank K A) := by
    simp [G,Witness.selectedGroup, h₂,spanningSize]
  have he : B ∪ H.axes = U.biUnion id := by
    rw [hh,← show (insert B (U.erase B)).biUnion id = B ∪ (U.erase B).biUnion id from
      biUnion_insert,insert_erase hb]
  have hm := G.move_left H hf hw.bottom.2.2.le (cutRank_compl T S).le a hlen hg.subset hgh
  rw [he] at hm
  exact hm.trans (selected_rank_le hw hf h₂ (hu hb))

/-- This covers either orientation of a proper union of whole groups,
by complementing the side containing the unselected axes. -/
theorem selected_union_rank (hw : Witness T L R S) (ht : T ≠ 0)
    (hs : ∀ i j, SameComponent T i j)
    (hf : UniformFamily p.V (family T L R S) F A) (h₂ : finrank K A = 2)
    (hu : U ⊆ F) (hne : U.Nonempty) (hc : (U.biUnion id)ᶜ.Nonempty) :
    cutRank T (U.biUnion id) = 2 := by
  refine le_antisymm (selected_union_rank_le hw ht hf h₂ hu hne) ?_
  obtain ⟨B,hb⟩ := hne
  have hl : (U.biUnion id).Nonempty :=
    (block_nonempty (hf.subset (hu hb))).mono (fun _ hi => mem_biUnion.mpr ⟨B,hb,hi⟩)
  rw [← partialRank_compl]
  exact linked_two hs hl hc disjoint_compl_right

theorem selected_boundary (hw : Witness T L R S) (ht : T ≠ 0)
    (hf : UniformFamily p.V (family T L R S) F A) (h₂ : finrank K A = 2)
    (hb : B ∈ F) (hx : X ∈ F) (hxb : X ≠ B) (hr : (X ∪ B)ᶜ.Nonempty) :
    RankBoundary T 2 B X (X ∪ B)ᶜ := by
  refine ⟨block_nonempty (hf.subset hx),hr,blocks_disjoint (hf.subset hx) (hf.subset hb) hxb,
    rfl,selected_rank_le hw hf h₂ hx,?_⟩
  have hu : ({X,B} : Finset (Finset I)) ⊆ F := insert_subset hx (singleton_subset_iff.mpr hb)
  rw [cutRank_compl]
  simpa only [biUnion_insert,singleton_biUnion,id_eq] using
    selected_union_rank_le hw ht hf h₂ hu (insert_nonempty _ _)

/-- Y is a whole selected block on the right. The right boundary may
also include arbitrarily many other axes. -/
theorem selected_interior (hw : Witness T L R S) (ht : T ≠ 0)
    (hf : UniformFamily p.V (family T L R S) F A) (h₂ : finrank K A = 2)
    (hb : B ∈ F) (hx : X ∈ F) (hy : Y ∈ F)
    (hxb : Disjoint X B) (hyx : Disjoint Y (X ∪ B))
    (hp : P ⊆ B) (hne : P.Nonempty) (hn : P ≠ B) : 2 < cutRank T (X ∪ P) := by
  have ho : B ∈ openBlocks F (X ∪ P) := by
    refine mem_openBlocks.mpr ⟨hb,hne.mono (fun _ hi =>
      mem_inter.mpr ⟨hp hi,mem_union_right _ hi⟩),fun h => hn (Subset.antisymm hp ?_)⟩
    exact fun _ hi => (mem_union.mp (h hi)).resolve_left (disjoint_right.mp hxb hi)
  have e (E : Finset I) : ({E} : Finset (Finset I)).card = spanningSize (finrank K A) := by
    rw [h₂]; simp [spanningSize]
  by_contra! h
  have hr := hw.frozen_budget (Q := X ∪ P) ht hf (singleton_subset_iff.mpr hx) (singleton_subset_iff.mpr hy)
    (e X) (e Y) (by simp)
    (by simpa using hyx.mono_right (union_subset_union (Subset.refl X) hp))
    (singleton_subset_iff.mpr ho) (singleton_nonempty _) (by omega)
  rw [h₂,card_singleton] at hr
  omega

end TTOrder.Selection
