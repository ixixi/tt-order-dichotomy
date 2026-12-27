module

public import TTOrder.Algebra.Module.Restore
public import TTOrder.Algebra.Product
public import TTOrder.Algebra.Open.Count

/-! Apply the frozen-module result directly to the selected blocks of
a rank witness. The bound counts any nonempty set of selected openings
between the designated whole groups, with all other axes left in place. -/

@[expose] public section
namespace TTOrder.Product.Witness

open Module

variable {I K : Type} [Fintype I] [DecidableEq I] [Field K] [Infinite K]
  {n : I → ℕ} {T : Tensor K n} {L R S Q : Finset I} {J : Finset (Finset I)}
  {p : Pivot T (outer T L R S) Sᶜ (cutRank T S)}
  {A : Subalgebra K (Matrix (Fin (cutRank T S)) (Fin (cutRank T S)) K)}

noncomputable def selectedGroup (hw : Witness T L R S)
    (h : UniformFamily p.V (family T L R S) J A)
    {U : Finset (Finset I)} (hu : U ⊆ J) :
    Group T (outer T L R S) Sᶜ (cutRank T S) J where
  xs := U.toList
  nodup := Finset.nodup_toList _
  pairwise := (Finset.nodup_toList _).pairwise_of_forall_ne fun _ hb _ he =>
    blocks_disjoint (h.subset (hu (Finset.mem_toList.mp hb)))
      (h.subset (hu (Finset.mem_toList.mp he)))
  inside _ hb := hu (Finset.mem_toList.mp hb)
  tight _ hb := hw.tight (h.subset (hu (Finset.mem_toList.mp hb)))

private theorem group_disjoint (hw : Witness T L R S)
    (h : UniformFamily p.V (family T L R S) J A) {U V : Finset (Finset I)}
    (hu : U ⊆ J) (hv : V ⊆ J) (hd : Disjoint U V) :
    Disjoint (hw.selectedGroup h hu).axes (hw.selectedGroup h hv).axes := by
  simp only [Group.axes,selectedGroup,Finset.toList_toFinset]
  apply Finset.disjoint_left.mpr
  intro i hi hj
  obtain ⟨B,hb,hi⟩ := Finset.mem_biUnion.mp hi
  obtain ⟨E,he,hj⟩ := Finset.mem_biUnion.mp hj
  have hne : B ≠ E := fun e => Finset.disjoint_left.mp hd hb (e ▸ he)
  exact Finset.disjoint_left.mp (blocks_disjoint (h.subset (hu hb)) (h.subset (hv he)) hne) hi hj

/-- With two frozen groups and a nonempty collection of open selected
blocks, a good cut pays at least the dimension of A plus their count. -/
theorem frozen_budget (hw : Witness T L R S) (hn : T ≠ 0)
    (h : UniformFamily p.V (family T L R S) J A) {U V W : Finset (Finset I)}
    (hu : U ⊆ J) (hv : V ⊆ J) (hu' : U.card = spanningSize (finrank K A))
    (hv' : V.card = spanningSize (finrank K A))
    (hl : ∀ B ∈ U, B ⊆ Q) (hr : ∀ B ∈ V, Disjoint B Q)
    (ho : W ⊆ openBlocks J Q) (hne : W.Nonempty) (hg : cutRank T Q ≤ 4) :
    finrank K A + W.card ≤ cutRank T Q := by
  obtain ⟨a,_⟩ := Function.ne_iff.mp hn
  have wo := fun B hb => mem_openBlocks.mp (ho (x := B) hb)
  have hW : W ⊆ J := fun B hb => (wo B hb).1
  have dl : Disjoint W U :=
    Finset.disjoint_left.mpr fun B hb hu => (wo B hb).2.2 (hl B hu)
  have dr : Disjoint W V := by
    apply Finset.disjoint_left.mpr
    intro B hb hv
    obtain ⟨i,hi⟩ := (wo B hb).2.1
    exact Finset.disjoint_left.mp (hr B hv) (Finset.mem_inter.mp hi).1 (Finset.mem_inter.mp hi).2
  let w : Placement T (outer T L R S) Sᶜ (cutRank T S) J Q := {
    left := hw.selectedGroup h hu
    right := hw.selectedGroup h hv
    opened := hw.selectedGroup h hW
    hl := by
      simp only [Group.axes,selectedGroup,Finset.toList_toFinset]
      intro i hi
      obtain ⟨B,hb,hi⟩ := Finset.mem_biUnion.mp hi
      exact hl B hb hi
    hr := by
      simp only [Group.axes,selectedGroup,Finset.toList_toFinset]
      apply Finset.disjoint_left.mpr
      intro i hi
      obtain ⟨B,hb,hi⟩ := Finset.mem_biUnion.mp hi
      exact Finset.disjoint_left.mp (hr B hb) hi
    dl := hw.group_disjoint h hW hu dl
    dr := hw.group_disjoint h hW hv dr }
  have el : w.left.xs.length = spanningSize (finrank K A) := (Finset.length_toList _).trans hu'
  have er : w.right.xs.length = spanningSize (finrank K A) := (Finset.length_toList _).trans hv'
  have eo : w.opened.xs.length = W.card := Finset.length_toList _
  have hc := hw.bottom.2.2.le
  have hd := (cutRank_compl T S).le
  have hcost := w.additional_rank h hc hd a el er (fun B hb =>
    let hB := wo B (Finset.mem_toList.mp hb)
    hw.strict (h.subset hB.1) hB.2.1 hB.2.2)
  rw [eo] at hcost
  let : CommRing A := h.commRing
  have hdim := w.dimension h hc hd a el er
  have hpos := Finset.card_pos.mpr hne
  have hf := p.context_faithful h Q (w.background_base p) a
  have hle := small_faithful (M := Frozen.space (p.context A Q (w.background p)))
    _ hf (by omega)
  omega

end TTOrder.Product.Witness
