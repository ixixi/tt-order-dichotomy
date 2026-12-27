module

public import TTOrder.Upper.Components.Rank

/-! Paths can be projected independently onto rank-one factors and then
concatenated in any order. The word on a factor contains only its own axes. -/

@[expose] public section
namespace TTOrder

variable {I K : Type} [Fintype I] [DecidableEq I] [Field K] {n : I → ℕ}
  {T : Tensor K n} {C D : Finset I} {a : Coord n} {b : ℕ} {w : List I}

theorem rank_one_inter (hn : T ≠ 0) (hc : cutRank T C = 1) (P : Finset I) :
    cutRank T (P ∩ C) ≤ cutRank T P := by
  have hs : C ⊆ Finset.univ := Finset.subset_univ C
  obtain ⟨z,hz⟩ := partialRank_attained T (disjoint_compl_right.mono_left hs)
  apply project_rank hs (Finset.subset_univ P) z
  rw [hz,hc,Finset.compl_univ,partialRank_one_side hn]

theorem rank_one_union (hn : T ≠ 0) (hc : cutRank T C = 1) (P : Finset I) :
    cutRank T (C ∪ P) ≤ cutRank T P := by
  rw [← cutRank_compl T (C ∪ P),← cutRank_compl T P, Finset.compl_union,Finset.inter_comm]
  exact rank_one_inter hn ((cutRank_compl T C).trans hc) _

theorem rank_one_prepend (hn : T ≠ 0) (hc : cutRank T C = 1) (hd : Disjoint C D)
    (hw : Walk (cutRank T) b ∅ D w) : Walk (cutRank T) b C (C ∪ D) w := by
  refine ⟨Finset.subset_union_left,hw.2.1,?_,?_⟩
  · ext i
    have he : i ∈ D → i ∉ C := fun hi => Finset.disjoint_right.mp hd hi
    simp only [List.mem_toFinset,hw.mem,Finset.mem_sdiff,Finset.mem_union,Finset.notMem_empty]
    tauto
  · intro t ht
    exact (rank_one_union hn hc _).trans (by simpa [cutAt] using hw.2.2.2 t ht)

/-- A walk on just C tests either the original tensor or its coordinate
factor with exactly the same result. -/
theorem axisFactor_walk_iff (ha : T a ≠ 0) (hc : cutRank T C ≤ 1) :
    Walk (cutRank (axisFactor T a C)) b ∅ C w ↔ Walk (cutRank T) b ∅ C w := by
  constructor <;> intro hw <;> refine ⟨hw.1,hw.2.1,hw.2.2.1,?_⟩ <;> intro t ht
  · have h := hw.2.2.2 t ht
    rwa [axisFactor_rank ha hc, Finset.inter_eq_left.mpr (hw.inside ht).2] at h
  · rw [axisFactor_rank ha hc, Finset.inter_eq_left.mpr (hw.inside ht).2]
    exact hw.2.2.2 t ht

/-- The factor may also be treated as a tensor on all axes. Append all
ignored axes in any order after reading C. -/
theorem axisFactor_hasOrder_iff (ha : T a ≠ 0) (hc : cutRank T C ≤ 1) (hb : 1 ≤ b) :
    HasOrder (axisFactor T a C) b ↔ Reach (cutRank T) b ∅ C := by
  rw [← reach_univ_iff _ hb]
  constructor
  · rintro ⟨u,hu⟩
    refine ⟨_,(axisFactor_walk_iff ha hc).mp (walk_project hu
      (Finset.empty_subset _) (Finset.subset_univ _) ?_)⟩
    intro P _ _
    rw [axisFactor_rank ha hc,axisFactor_rank ha hc,Finset.inter_assoc,Finset.inter_self]
  · rintro ⟨u,hu⟩
    let v := (Finset.univ \ C).toList
    have hv : Walk (cutRank (axisFactor T a C)) b C Finset.univ v := by
      refine ⟨Finset.subset_univ _,Finset.nodup_toList _,Finset.toList_toFinset _,fun t _ => ?_⟩
      rw [axisFactor_rank ha hc, cutAt, Finset.inter_eq_right.mpr Finset.subset_union_left]
      exact hc.trans hb
    exact ⟨_,walk_append ((axisFactor_walk_iff ha hc).mpr hu) hv⟩

variable [Infinite K]

theorem component_walk (hn : T ≠ 0) (hc : C ∈ components T) (hb : 1 ≤ b)
    (hw : Fits T b w) : Walk (cutRank T) b ∅ C (w.filter (· ∈ C)) :=
  walk_project ((walk_univ_iff T hb).mpr hw) (Finset.empty_subset _) (Finset.subset_univ _)
    (fun P _ _ => rank_one_inter hn (component_rank hn hc) P)

private theorem walk_class_list (hn : T ≠ 0) (hb : 1 ≤ b) (u : Finset I → List I)
    (hw : ∀ C ∈ components T, Walk (cutRank T) b ∅ C (u C))
    (cs : List (Finset I)) (hd : cs.Nodup) (hs : cs.toFinset ⊆ components T) :
    Walk (cutRank T) b ∅ (cs.toFinset.biUnion id) (cs.flatMap u) := by
  induction cs with
  | nil =>
    simp only [List.toFinset_nil,Finset.biUnion_empty,List.flatMap_nil]
    refine ⟨Finset.empty_subset _,List.nodup_nil,by simp,fun t _ => ?_⟩
    simpa [cutAt] using (cutRank_empty_le_one T).trans hb
  | cons C cs ih =>
    rw [List.toFinset_cons] at hs
    obtain ⟨hc,hcs⟩ := Finset.insert_subset_iff.mp hs
    obtain ⟨hne,hnd⟩ := List.nodup_cons.mp hd
    rw [List.toFinset_cons,Finset.biUnion_insert,id_eq,List.flatMap_cons]
    exact walk_append (hw C hc) (rank_one_prepend hn (component_rank hn hc)
      (component_disjoint_union hc hcs (by simpa)) (ih hnd hcs))

/-- Concatenate successful component words in any permutation of the classes. -/
theorem components_concat (hn : T ≠ 0) (hb : 1 ≤ b) (u : Finset I → List I)
    (hw : ∀ C ∈ components T, Walk (cutRank T) b ∅ C (u C))
    (cs : List (Finset I)) (hd : cs.Nodup) (hs : cs.toFinset = components T) :
    Fits T b (cs.flatMap u) := by
  apply (walk_univ_iff T hb).mp
  simpa only [hs,components_cover] using walk_class_list hn hb u hw cs hd hs.le

theorem hasOrder_iff_components (hn : T ≠ 0) (hb : 1 ≤ b) :
    HasOrder T b ↔ ∀ C ∈ components T, Reach (cutRank T) b ∅ C := by
  constructor
  · rintro ⟨w,hw⟩ C hc
    exact ⟨_,component_walk hn hc hb hw⟩
  · intro h
    unfold Reach at h
    choose! u hu using h
    exact ⟨_,components_concat hn hb u hu _ (Finset.nodup_toList _) (Finset.toList_toFinset _)⟩

theorem hasOrder_iff_factors (ha : T a ≠ 0) (hb : 1 ≤ b) :
    HasOrder T b ↔ ∀ C ∈ components T, HasOrder (axisFactor T a C) b := by
  have hn := ne_zero_of_entry ha
  rw [hasOrder_iff_components hn hb]
  exact forall_congr' fun _ => forall_congr' fun hc =>
    (axisFactor_hasOrder_iff ha (component_rank hn hc).le hb).symm

end TTOrder
