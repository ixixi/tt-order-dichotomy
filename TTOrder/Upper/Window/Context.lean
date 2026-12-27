module

public import TTOrder.Upper.Window.Test
public import TTOrder.Algebra.Switch

/-! A common context for a prescribed family of specialized blocks.
Only the left and right groups supply frozen variables. The remaining
members of that family are evaluated at the pivot base. -/

@[expose] public section
namespace TTOrder.Window

open Product Module Frozen

variable {I K : Type} [DecidableEq I] [Fintype I] [Field K] {n : I → ℕ}
  {T : Tensor K n} {J L R S Q B : Finset I} {w : List I} {q t : ℕ}
  {F G D U : Finset (Finset I)}
  {p : Pivot T (outer T L R S) Sᶜ (cutRank T S)}
  {A : Subalgebra K (Matrix (Fin (cutRank T S)) (Fin (cutRank T S)) K)}

noncomputable def context {C H : Finset I} {k : ℕ} (p : Pivot T C H k)
    (A : Subalgebra K (Matrix (Fin k) (Fin k) K)) (D : Finset (Finset I)) (Q : Finset I) :=
  p.context A Q (fun x y : Placement.Labels n =>
    p.F (splice (D.biUnion id) p.base (splice Q (Placement.rest p x) (Placement.rest p y))))

theorem context_separates (hf : UniformFamily p.V (family T L R S) F A)
    (D : Finset (Finset I)) (Q : Finset I) (a : Coord n) :
    letI : CommRing A := hf.commRing
    Separates (context p A D Q) := by
  let : CommRing A := hf.commRing
  apply p.context_separates A Q (x := fun _ => none) (y := fun _ => none) _ a
  change p.F (splice (D.biUnion id) p.base (splice Q p.base p.base)) = 1
  simp

variable [Infinite K] (W : Window J w G q) (hw : Witness T L R S)
  (hf : UniformFamily p.V (family T L R S) F A)

omit [Infinite K] in
theorem axes_disjoint {V : Finset (Finset I)} (hu : U ⊆ family T L R S)
    (hv : V ⊆ family T L R S) (hd : Disjoint U V) :
    Disjoint (U.biUnion id) (V.biUnion id) := by
  refine Finset.disjoint_left.mpr ?_
  intro i hi hj
  obtain ⟨B,hb,hi⟩ := Finset.mem_biUnion.mp hi
  obtain ⟨E,he,hj⟩ := Finset.mem_biUnion.mp hj
  have hne : B ≠ E := fun e => Finset.disjoint_left.mp hd hb (e ▸ he)
  exact Finset.disjoint_left.mp (blocks_disjoint (hu hb) (hv he) hne) hi hj

noncomputable def placement (hg : G ⊆ F) (hu : U ⊆ F)
    (hd : Disjoint U (W.left ∪ W.right)) (ha : W.a ≤ t) (hb : t ≤ W.b) :
    Placement T (outer T L R S) Sᶜ (cutRank T S) F (cutAt J w t) where
  left := hw.selectedGroup hf (W.left_subset.trans hg)
  right := hw.selectedGroup hf (W.right_subset.trans hg)
  opened := hw.selectedGroup hf hu
  hl := by
    simp only [Group.axes,Witness.selectedGroup,Finset.toList_toFinset]
    intro i hi
    obtain ⟨B,hB,hi⟩ := Finset.mem_biUnion.mp hi
    exact W.left_frozen ha B hB hi
  hr := by
    simp only [Group.axes,Witness.selectedGroup,Finset.toList_toFinset]
    exact (Finset.disjoint_biUnion_left ..).mpr (W.right_frozen hb)
  dl := by
    simp only [Group.axes,Witness.selectedGroup,Finset.toList_toFinset]
    exact axes_disjoint (hu.trans hf.subset) (W.left_subset.trans (hg.trans hf.subset))
      (Finset.disjoint_union_right.mp hd).1
  dr := by
    simp only [Group.axes,Witness.selectedGroup,Finset.toList_toFinset]
    exact axes_disjoint (hu.trans hf.subset) (W.right_subset.trans (hg.trans hf.subset))
      (Finset.disjoint_union_right.mp hd).2

theorem placement_axes (hg : G ⊆ F) (hu : U ⊆ F)
    (hd : Disjoint U (W.left ∪ W.right)) (ha : W.a ≤ t) (hb : t ≤ W.b) :
    (W.placement hw hf hg hu hd ha hb).allAxes = (W.left ∪ U ∪ W.right).biUnion id := by
  simp only [placement,Placement.allAxes,Group.axes,Witness.selectedGroup,
    Finset.toList_toFinset,Finset.union_biUnion]

theorem placement_context (hg : G ⊆ F) (hu : U ⊆ F)
    (hd : Disjoint U (W.left ∪ W.right)) (ha : W.a ≤ t) (hb : t ≤ W.b)
    (he : W.left ∪ U ∪ W.right = D) :
    p.context A (cutAt J w t) ((W.placement hw hf hg hu hd ha hb).background p) =
      context p A D (cutAt J w t) := by
  unfold context Placement.background
  rw [W.placement_axes hw hf hg hu hd ha hb,he]

include hw in
/-- Move between placements at actual path times and a context indexed
only by the fixed family D and the current cut. -/
theorem context_bound (ht : T ≠ 0) (hq : q = spanningSize (finrank K A))
    (hg : G ⊆ F) (hd : D ⊆ F) (hlr : W.left ∪ W.right ⊆ D) (hB : B ∈ D)
    (ha : W.a ≤ t) (hb : t ≤ W.b) (ho : B ∈ openBlocks G (cutAt J w t)) :
    letI : CommRing A := hf.commRing
    let f := context p A D (cutAt J w t)
    let r := (blocks fun x y => coordinates f (value hf (hd hB) (cutAt J w t) x y)).rank
    finrank K (space f) + 1 ≤ r ∧ r ≤ cutRank T (cutAt J w t) := by
  let U := D \ (W.left ∪ W.right)
  have hu : U ⊆ F := Finset.sdiff_subset.trans hd
  have hn : Disjoint U (W.left ∪ W.right) :=
    Finset.disjoint_left.mpr fun _ e => (Finset.mem_sdiff.mp e).2
  have he : W.left ∪ U ∪ W.right = D := by
    ext E
    have h := @hlr E
    simp only [U,Finset.mem_union,Finset.mem_sdiff] at h ⊢
    tauto
  have hm : B ∈ U := by
    refine Finset.mem_sdiff.mpr ⟨hB,?_⟩
    intro h
    rcases Finset.mem_union.mp h with h | h
    · exact (mem_openBlocks.mp ho).2.2 (W.left_frozen ha B h)
    exact touched_iff.mp (mem_openBlocks.mp ho).2.1 (W.right_frozen hb B h)
  let v := W.placement hw hf hg hu hn ha hb
  have hl : v.left.xs.length = spanningSize (finrank K A) :=
    (Finset.length_toList _).trans (W.left_card.trans hq)
  have hr : v.right.xs.length = spanningSize (finrank K A) :=
    (Finset.length_toList _).trans (W.right_card.trans hq)
  have hv : B ⊆ v.opened.axes := v.opened.subset (Finset.mem_toList.mpr hm)
  have htest := test_bound ht hw hf v hl hr (hd hB) hv (open_subset hg _ ho)
  have eq : p.context A (cutAt J w t) (v.background p) = context p A D (cutAt J w t) :=
    W.placement_context hw hf hg hu hn ha hb he
  rw [eq] at htest
  exact htest

end TTOrder.Window
