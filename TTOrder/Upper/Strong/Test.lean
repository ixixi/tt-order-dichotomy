module

public import TTOrder.Upper.Strong.Boundary
public import TTOrder.Upper.Selection.Context

/-! A whole selected block on each side makes the action faithful.
Specializing the tested block leaves a contraction across a rank-two
boundary, so the action has dimension two and is regular. -/

@[expose] public section
namespace TTOrder.Selection

open Module Product Frozen Finset

variable {I K : Type} [Fintype I] [DecidableEq I] [Field K]
  {n : I → ℕ} {T : Tensor K n} {L R S B X Y P Q : Finset I}
  {F H : Finset (Finset I)}

section General

variable {C D : Finset I} {k : ℕ} {A : Subalgebra K (Matrix (Fin k) (Fin k) K)}
  {p : Pivot T C D k}

theorem regular_context (hf : UniformFamily p.V H F A) (v : Placement T C D k F Q)
    (hc : cutRank T C ≤ k) (hd : cutRank T D ≤ k) (a : Coord n)
    (hl : v.left.xs.length = spanningSize (finrank K A))
    (hr : v.right.xs.length = spanningSize (finrank K A))
    (h₂ : finrank K A = 2) (hs : (v.specialized p).rank ≤ 2) :
    letI : CommRing A := hf.commRing
    let f := p.context A Q (v.background p)
    Realizes (K := K) (A := A) (M := space f) (action f) .regular := by
  let : CommRing A := hf.commRing
  let f := p.context A Q (v.background p)
  have hm : finrank K (space f) ≤ 2 := (v.dimension hf hc hd a hl hr).trans_le hs
  have hi := p.context_faithful hf Q (v.background_base p) a
  have he := small_faithful (K := K) (A := A) (M := space f) (action f) hi (hm.trans (by decide))
  exact faithful_two_regular (K := K) (A := A) (M := space f) (action f) hi h₂ (le_antisymm hm (h₂.ge.trans he))

end General

variable [Infinite K] {p : Pivot T (outer T L R S) Sᶜ (cutRank T S)}
  {A : Subalgebra K (Matrix (Fin (cutRank T S)) (Fin (cutRank T S)) K)}

/-- Equality at each internal split, including both endpoints.
Only B varies. X and Y remain whole at the left and right, respectively. -/
theorem regular_cut (hw : Witness T L R S) (ht : T ≠ 0)
    (hf : UniformFamily p.V (family T L R S) F A) (h₂ : finrank K A = 2)
    (hb : B ∈ F) (hx : X ∈ F) (hy : Y ∈ F)
    (hxb : Disjoint X B) (hyx : Disjoint Y (X ∪ B)) (hp : P ⊆ B) :
    test hf B .regular P = cutRank T (X ∪ P) := by
  obtain ⟨a,_⟩ := Function.ne_iff.mp ht
  let v : Placement T (outer T L R S) Sᶜ (cutRank T S) F (X ∪ P) := {
    left := hw.selectedGroup hf (singleton_subset_iff.mpr hx)
    right := hw.selectedGroup hf (singleton_subset_iff.mpr hy)
    opened := hw.selectedGroup hf (singleton_subset_iff.mpr hb)
    hl := by simp [Group.axes,Witness.selectedGroup]
    hr := by
      simpa [Group.axes,Witness.selectedGroup] using
        hyx.mono_right (union_subset_union (Subset.refl X) hp)
    dl := by simpa [Group.axes,Witness.selectedGroup] using hxb.symm
    dr := by simpa [Group.axes,Witness.selectedGroup] using (disjoint_union_right.mp hyx).2.symm }
  have hl : v.left.xs.length = spanningSize (finrank K A) := by
    simp [v,Witness.selectedGroup,h₂,spanningSize]
  have hr : v.right.xs.length = spanningSize (finrank K A) := by
    simp [v,Witness.selectedGroup,h₂,spanningSize]
  have he : v.opened.axes = B := by simp [v,Group.axes,Witness.selectedGroup]
  have hs : (v.specialized p).rank ≤ 2 := by
    refine le_trans (contracted_rank_le T _ _ ?_ ?_) (selected_rank_le hw hf h₂ hx)
    · intro i hi
      obtain ⟨h,h'⟩ := mem_sdiff.mp hi
      exact (mem_union.mp h).resolve_right fun hi => h' (he.symm ▸ hp hi)
    exact disjoint_left.mpr fun _ hi hj =>
      mem_compl.mp (mem_sdiff.mp hj).1 (mem_union_left _ hi)
  have hc := hw.bottom.2.2.le
  have hd := (cutRank_compl T S).le
  have ht' := regular_context hf v hc hd a hl hr h₂ hs
  have eq : B ∩ (X ∪ P) = P := by
    rw [inter_union_distrib_left,disjoint_iff_inter_eq_empty.mp hxb.symm,empty_union,
      inter_eq_right.mpr hp]
  exact ((congrArg (test hf B .regular) eq.symm).trans (test_inter hf B (X ∪ P) .regular)).trans
    (placement_rank hf v hc hd a hl hr hb he .regular ht').symm

end TTOrder.Selection
