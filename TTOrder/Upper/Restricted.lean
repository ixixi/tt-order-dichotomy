module

public import TTOrder.Upper.Components

/-! Component tensors on their own physical axes. Removing the ignored
axes gives a true single-component instance for the product argument.
Mapping subtype values back to the original names preserves the cuts
of every prefix. -/

@[expose] public section
namespace TTOrder

variable {I K : Type} [Fintype I] [DecidableEq I] [Field K] {n : I → ℕ}
  {T : Tensor K n} {C : Finset I} {a : Coord n} {b : ℕ}

/-- Delete the axes off C, evaluating them at the specified coordinates. -/
def factorOn (T : Tensor K n) (a : Coord n) (C : Finset I) :
    Tensor K (fun i : ↥C => n i) :=
  fun x => T (fun i => if h : i ∈ C then x ⟨i,h⟩ else a i)

omit [Fintype I] in
theorem factorOn_ne_zero (ha : T a ≠ 0) (C : Finset I) : factorOn T a C ≠ 0 := by
  apply ne_zero_of_entry (T := factorOn T a C) (a := fun i => a i)
  simpa [factorOn] using ha

namespace Restricted

omit [Fintype I] in
theorem mem_image {S : Finset ↥C} (i : ↥C) :
    i.val ∈ S.image Subtype.val ↔ i ∈ S := by
  constructor
  · intro h
    obtain ⟨j,hj,he⟩ := Finset.mem_image.mp h
    exact Subtype.ext he ▸ hj
  · exact fun hi => Finset.mem_image.mpr ⟨i,hi,rfl⟩

omit [Fintype I] in
theorem image_subset (S : Finset ↥C) : S.image Subtype.val ⊆ C :=
  Finset.image_subset_iff.mpr fun i _ => i.property

omit [Fintype I] in
theorem image_univ (C : Finset I) : Finset.univ.image (@Subtype.val I (· ∈ C)) = C := by
  apply Finset.Subset.antisymm (image_subset _)
  exact fun i hi => Finset.mem_image.mpr ⟨⟨i,hi⟩,Finset.mem_univ _,rfl⟩

omit [Fintype I] [Field K] in
private theorem cut_matrix (T : Tensor K n) (a : Coord n) (S : Finset ↥C) :
    fullCut (axisFactor T a C) (S.image Subtype.val) =
      (fullCut (factorOn T a C) S).submatrix
        (fun x i => x i) (fun y i => y i) := by
  ext x y
  simp only [fullCut,Matrix.of_apply,Matrix.submatrix_apply,axisFactor,factorOn]
  congr 1
  funext i
  by_cases hi : i ∈ C
  · have h : i ∈ S.image Subtype.val ↔ (⟨i,hi⟩ : ↥C) ∈ S := mem_image (S := S) ⟨i,hi⟩
    simp [patch,hi,h]
  · simp [patch,hi]

theorem rank (T : Tensor K n) (a : Coord n) (S : Finset ↥C) :
    cutRank (factorOn T a C) S = cutRank (axisFactor T a C) (S.image Subtype.val) := by
  let e (x : Cells n C) : Coord n := fun i => if h : i ∈ C then x ⟨i,h⟩ else a i
  let r (x : Coord n) : Cells n C := fun i => x i
  have hr : r ∘ e = id := by funext x i; simp [r,e,i.property]
  rw [← fullCut_rank _ _ (r a),← fullCut_rank _ _ a,cut_matrix]
  refine le_antisymm ?_ (Matrix.rank_submatrix_le ..)
  have h := ((fullCut (factorOn T a C) S).submatrix r r).rank_submatrix_le e e
  rwa [Matrix.submatrix_submatrix,hr,Matrix.submatrix_id_id] at h

end Restricted

theorem factorOn_rank (ha : T a ≠ 0) (hc : cutRank T C ≤ 1) (S : Finset ↥C) :
    cutRank (factorOn T a C) S = cutRank T (S.image Subtype.val) := by
  rw [Restricted.rank,axisFactor_rank ha hc,Finset.inter_eq_left.mpr (Restricted.image_subset S)]

/-- Every pair of distinct remaining axes is adjacent. Otherwise the
component of the first axis would give a separating rank-one cut,
which the pair test in the original component forbids. -/
theorem factorOn_single [Infinite K] (ha : T a ≠ 0) (hc : C ∈ components T)
    (i j : ↥C) : SameComponent (factorOn T a C) i j := by
  by_contra h
  let S := component (factorOn T a C) i
  have hi : i ∈ S := mem_component.mpr (.inl rfl)
  have hj : j ∉ S := fun hj => h (mem_component.mp hj)
  have h₀ : cutRank (factorOn T a C) S = 1 :=
    component_rank (factorOn_ne_zero ha C) (component_mem _ i)
  rw [factorOn_rank ha (component_rank (ne_zero_of_entry ha) hc).le] at h₀
  have h₁ : Disjoint (S.image Subtype.val) {j.val} :=
    Finset.disjoint_singleton_right.mpr (fun hj' => hj ((Restricted.mem_image j).mp hj'))
  have h₂ : ({i.val} : Finset I) ⊆ S.image Subtype.val :=
    Finset.singleton_subset_iff.mpr ((Restricted.mem_image i).mpr hi)
  have h₃ := component_partialRank hc (Finset.singleton_subset_iff.mpr i.property)
    (Finset.singleton_subset_iff.mpr j.property) (h₁.mono_left h₂)
    (Finset.singleton_nonempty _) (Finset.singleton_nonempty _)
  have hh := h₃.trans (partialRank_sound T h₂ h₁)
  omega

/-- The exact word correspondence, without any unused letters. -/
theorem factorOn_walk_iff (ha : T a ≠ 0) (hc : cutRank T C ≤ 1) (u : List ↥C) :
    Walk (cutRank (factorOn T a C)) b ∅ Finset.univ u ↔
      Walk (cutRank T) b ∅ C (u.map Subtype.val) := by
  have h : u.toFinset.image Subtype.val = C ↔ u.toFinset = Finset.univ := by
    exact ⟨fun e => Finset.image_injective Subtype.val_injective
      (e.trans (Restricted.image_univ C).symm),fun e => by rw [e,Restricted.image_univ]⟩
  simp only [Walk,Finset.empty_subset,true_and,Finset.sdiff_empty,
    List.nodup_map_iff Subtype.val_injective,List.toFinset_map,h,List.length_map,
    cutAt,Finset.empty_union,← List.map_take,factorOn_rank ha hc]

theorem factorOn_hasOrder_iff (ha : T a ≠ 0) (hc : cutRank T C ≤ 1) (hb : 1 ≤ b) :
    HasOrder (factorOn T a C) b ↔ Reach (cutRank T) b ∅ C := by
  rw [← reach_univ_iff _ hb]
  constructor
  · rintro ⟨u,hu⟩
    exact ⟨_,(factorOn_walk_iff ha hc u).mp hu⟩
  · rintro ⟨w,hw⟩
    have h (i) (hi : i ∈ w) : i ∈ C := ((hw.mem i).mp hi).1
    refine ⟨w.attachWith (· ∈ C) h,(factorOn_walk_iff ha hc _).mpr ?_⟩
    rwa [List.attachWith_map_subtype_val]

theorem hasOrder_iff_factorOn [Infinite K] (ha : T a ≠ 0) (hb : 1 ≤ b) :
    HasOrder T b ↔ ∀ C ∈ components T, HasOrder (factorOn T a C) b := by
  have hn := ne_zero_of_entry ha
  rw [hasOrder_iff_components hn hb]
  exact forall_congr' fun _ => forall_congr' fun hc =>
    (factorOn_hasOrder_iff ha (component_rank hn hc).le hb).symm

/-- Filter any successful global word and recover its order on the
component's own type of axes. -/
theorem factorOn_project [Infinite K] (ha : T a ≠ 0) (hc : C ∈ components T)
    (hb : 1 ≤ b) {w : List I} (hw : Fits T b w) :
    ∃ u : List ↥C, Fits (factorOn T a C) b u ∧ u.map Subtype.val = w.filter (· ∈ C) := by
  have hn := ne_zero_of_entry ha
  have h := component_walk hn hc hb hw
  let v := w.filter (· ∈ C)
  have he (i) (hi : i ∈ v) : i ∈ C := ((h.mem i).mp hi).1
  refine ⟨v.attachWith (· ∈ C) he,?_,List.attachWith_map_subtype_val _⟩
  rw [← walk_univ_iff _ hb, factorOn_walk_iff ha (component_rank hn hc).le,
      List.attachWith_map_subtype_val]
  exact h

theorem factorOn_concat [Infinite K] (ha : T a ≠ 0) (hb : 1 ≤ b)
    (u : (C : Finset I) → List ↥C)
    (hu : ∀ C ∈ components T, Fits (factorOn T a C) b (u C))
    (cs : List (Finset I)) (hd : cs.Nodup) (hs : cs.toFinset = components T) :
    Fits T b (cs.flatMap fun C => (u C).map Subtype.val) := by
  have hn := ne_zero_of_entry ha
  apply components_concat hn hb _ _ cs hd hs
  intro C hc
  exact (factorOn_walk_iff ha (component_rank hn hc).le _).mp
    ((walk_univ_iff _ hb).mpr (hu C hc))

end TTOrder
