module

public import TTOrder.Upper.Window.Persistence
public import TTOrder.Upper.Window.Whole

/-! Windows for deletion and restoration (§6). The rejection theorem
uses the full selected family. After deletion the star is fixed before
the input walk. Restoration uses exactly the chosen subfamily D. -/

@[expose] public section
namespace TTOrder.Window

open Product Module Frozen

variable {I K : Type} [DecidableEq I] [Fintype I] [Field K] [Infinite K] {n : I → ℕ}
  {T : Tensor K n} {L R S Q Q' B : Finset I} {F D U V : Finset (Finset I)}
  {p : Pivot T (outer T L R S) Sᶜ (cutRank T S)}
  {A : Subalgebra K (Matrix (Fin (cutRank T S)) (Fin (cutRank T S)) K)}

/-- Moving axes within D leaves the context unchanged, with exactly the
same identification of the algebra and the exterior labels. -/
theorem context_congr (hw : Witness T L R S) (hf : UniformFamily p.V (family T L R S) F A)
    (hd : D ⊆ F) (he : Q \ D.biUnion id = Q' \ D.biUnion id) :
    context p A D Q = context p A D Q' := by
  have outside : Disjoint (D.biUnion id) (outer T L R S ∪ Sᶜ) := by
    simpa only [Group.axes,Witness.selectedGroup,Finset.toList_toFinset] using
      (hw.selectedGroup hf hd).outside
  have hm (i) (hi : i ∉ D.biUnion id) : i ∈ Q ↔ i ∈ Q' := by
    simpa only [Finset.mem_sdiff,hi,not_false_eq_true,and_true] using
      (show i ∈ Q \ D.biUnion id ↔ i ∈ Q' \ D.biUnion id by rw [he])
  funext x y
  have hxy (Z : Finset I) (hz : Z ⊆ outer T L R S ∪ Sᶜ) :
      (fun i : {i // i ∈ Z} => patch Q x.1 y.1 i) =
      (fun i : {i // i ∈ Z} => patch Q' x.1 y.1 i) := by
    funext i
    simp only [patch,hm _ (Finset.disjoint_right.mp outside (hz i.property))]
  have hsp : splice (D.biUnion id) p.base (splice Q (Placement.rest p x.2)
      (Placement.rest p y.2)) = splice (D.biUnion id) p.base
      (splice Q' (Placement.rest p x.2) (Placement.rest p y.2)) := by
    funext i
    by_cases hi : i ∈ D.biUnion id
    · simp [splice,hi]
    simp only [splice,hm i hi]
  ext a
  simp only [context,Pivot.context,LinearMap.coe_mk,AddHom.coe_mk,hsp,
    hxy _ Finset.subset_union_left,hxy _ Finset.subset_union_right]

/-- The equality covers both endpoints as well as all internal cuts.
B may be the candidate or the previously deleted star. -/
theorem restore_one (ht : T ≠ 0) (hw : Witness T L R S)
    (hf : UniformFamily p.V (family T L R S) F A)
    (hd : D ⊆ F) (hu : U ⊆ D) (hv : V ⊆ D)
    (hl : U.card = spanningSize (finrank K A))
    (hr : V.card = spanningSize (finrank K A))
    (hl' : ∀ E ∈ U, E ⊆ Q) (hr' : ∀ E ∈ V, Disjoint E Q)
    (hb : B ∈ D) (hn : B ∉ U ∪ V)
    (whole : ∀ E ∈ D, E ≠ B → E ⊆ Q ∨ Disjoint E Q) :
    letI : CommRing A := hf.commRing
    cutRank T Q = (blocks fun x y => coordinates (context p A D Q) (value hf (hd hb) Q x y)).rank := by
  let : CommRing A := hf.commRing
  let W := D \ (U ∪ V)
  have hW : W ⊆ F := Finset.sdiff_subset.trans hd
  have hB : B ∈ W := Finset.mem_sdiff.mpr ⟨hb,hn⟩
  have hdis : Disjoint W (U ∪ V) := Finset.disjoint_left.mpr fun _ e => (Finset.mem_sdiff.mp e).2
  let v : Placement T (outer T L R S) Sᶜ (cutRank T S) F Q := {
    left := hw.selectedGroup hf (hu.trans hd)
    right := hw.selectedGroup hf (hv.trans hd)
    opened := hw.selectedGroup hf hW
    hl := by
      simp only [Group.axes,Witness.selectedGroup,Finset.toList_toFinset]
      intro i hi
      obtain ⟨E,he,hi⟩ := Finset.mem_biUnion.mp hi
      exact hl' E he hi
    hr := by
      simp only [Group.axes,Witness.selectedGroup,Finset.toList_toFinset]
      exact (Finset.disjoint_biUnion_left ..).mpr hr'
    dl := by
      simp only [Group.axes,Witness.selectedGroup,Finset.toList_toFinset]
      exact axes_disjoint (hW.trans hf.subset) (hu.trans (hd.trans hf.subset))
        (Finset.disjoint_union_right.mp hdis).1
    dr := by
      simp only [Group.axes,Witness.selectedGroup,Finset.toList_toFinset]
      exact axes_disjoint (hW.trans hf.subset) (hv.trans (hd.trans hf.subset))
        (Finset.disjoint_union_right.mp hdis).2 }
  have axis : v.allAxes = D.biUnion id := by
    have e : U ∪ W ∪ V = D := by
      rw [Finset.union_comm U,Finset.union_assoc]
      exact Finset.sdiff_union_of_subset (Finset.union_subset hu hv)
    have eq := congrArg (fun X : Finset (Finset I) => X.biUnion id) e
    simpa only [v,Placement.allAxes,Group.axes,Witness.selectedGroup,
      Finset.toList_toFinset,Finset.union_biUnion] using eq
  have eq : p.context A Q (v.background p) = context p A D Q := by
    unfold context Placement.background
    rw [axis]
  obtain ⟨a,_⟩ := Function.ne_iff.mp ht
  have el : v.left.xs.length = spanningSize (finrank K A) := (Finset.length_toList _).trans hl
  have er : v.right.xs.length = spanningSize (finrank K A) := (Finset.length_toList _).trans hr
  have hsub : B ⊆ v.opened.axes := v.opened.subset (Finset.mem_toList.mpr hB)
  have hs (E) (he : E ∈ v.opened.xs) : E ≠ B → E ⊆ Q ∨ Disjoint E Q :=
    whole E (Finset.mem_sdiff.mp (Finset.mem_toList.mp he)).1
  rw [v.open_rank hf hw.bottom.2.2.le (cutRank_compl T S).le a el er,eq]
  exact rank_whole hf v.opened _ (hd hb) hsub hs

end TTOrder.Window
