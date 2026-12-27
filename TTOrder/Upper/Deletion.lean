module

public import TTOrder.Upper.Endpoints

/-! A rank witness that survives deletion also certifies the projection
of every path. The test can be evaluated over an extension field while
the path and all cut ranks are over the input field. -/

@[expose] public section
namespace TTOrder

variable {I : Type} [Fintype I] [DecidableEq I] {J H L R S Y : Finset I} {i : I}
  {K F : Type} [Field K] [Field F] {n : I → ℕ} {T : Tensor K n}

theorem partialRank_sound_map (φ : K →+* F) (T : Tensor K n) :
    SoundTests (cutRank T) (partialRank (fun a => φ (T a))) := by
  intro A B X ha hb
  exact (partialRank_sound _ ha hb).trans_eq (cutRank_map T X φ)

theorem witness_projection (φ : K →+* F) (hy : Y ⊆ S) (hl : L ⊆ Y) (hr : Disjoint S R)
    (he : cutRank T Y = partialRank (fun a => φ (T a)) L R) :
    evaluationRank (fun a => φ (T a)) Y Sᶜ (disjoint_compl_right.mono_left hy) = cutRank T Y := by
  have hd : Disjoint Y Sᶜ := disjoint_compl_right.mono_left hy
  have hs : R ⊆ Sᶜ := fun _ h => Finset.mem_compl.mpr (Finset.disjoint_left.mp hr.symm h)
  have e := le_antisymm (partialRank_sound_map φ T (Finset.Subset.refl Y) hd)
    (he.trans_le (partialRank_mono _ hd hl hs))
  rwa [partialRank, dite_eq_left hd] at e

omit [Fintype I] in
theorem eraseBlocks_single {h : Test I} (hs : ∀ j, Block h L R j i → j = i) :
    eraseBlocks h L R S {i} = S.erase i := by
  classical
  ext j
  have hb : Block h L R j i ↔ j = i := ⟨hs j, by rintro rfl; exact ⟨.refl,.refl⟩⟩
  simp [eraseBlocks, hb, and_comm]

theorem delete_singleton (φ : K →+* F)
    (gain : LocalGain (capRank (cutRank T) 4)
      (capTest (partialRank (fun a => φ (T a))) 4))
    (hj : J ⊆ L) (hl : L ⊆ S) (hr : Disjoint S R)
    (he : cutRank T S = partialRank (fun a => φ (T a)) L R)
    (hgood : cutRank T S ≤ 4)
    (hm : MaximalBlock (capTest (partialRank (fun a => φ (T a))) 4) L R S i)
    (hs : ∀ j, Block (capTest (partialRank (fun a => φ (T a))) 4) L R j i → j = i) :
    J ⊆ S.erase i ∧ cutRank T (S.erase i) = cutRank T S ∧
      (Reach (cutRank T) 4 J S ↔ Reach (cutRank T) 4 J (S.erase i)) := by
  have h := implication_cube_four (partialRank_sound_map φ T) gain hl hr he hgood {i}
    (by rintro _ rfl; exact hm)
  rw [eraseBlocks_single hs] at h
  have hsub := hj.trans h.1
  refine ⟨hsub,h.2.2,?_⟩
  have hmore := Finset.insert_erase hm.1
  have heval := witness_projection φ (Finset.subset_insert i (S.erase i)) h.1
    (by rwa [hmore] : Disjoint (insert i (S.erase i)) R) (h.2.2.trans he)
  have hiff := single_axis_projection (b := 4) (T := T) φ hsub (Finset.notMem_erase i S)
    (by rwa [hmore]) heval
  rwa [hmore] at hiff

theorem small_witness_map (φ : K →+* F) (ht : T ≠ 0)
    (gain : LocalGain (capRank (cutRank T) 4)
      (capTest (partialRank (fun a => φ (T a))) 4))
    (hj : J ⊆ S) (hh : Disjoint S H) (hgood : cutRank T S ≤ 4) :
    ∃ L R, J ⊆ L ∧ H ⊆ R ∧ L ⊆ S ∧ Disjoint S R ∧
      partialRank (fun a => φ (T a)) L R = cutRank T S ∧
      L.card ≤ J.card + 3 ∧ R.card ≤ H.card + 3 := by
  have hn : (fun a => φ (T a)) ≠ (0 : Tensor F n) := by
    intro e
    apply ht
    funext a
    apply φ.injective
    exact (congrFun e a).trans (map_zero φ).symm
  exact small_witness_four (partialRank_sound_map φ T) gain hj hh
    (partialRank_pos hn (hh.mono_left hj)) hgood

end TTOrder
