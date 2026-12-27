module

public import TTOrder.Upper.Repair.Gap
public import TTOrder.Upper.Window.Tensor

/-! The frozen groups at a single gap control all unmodified prefixes.
Only the two newly inserted walks remain to be checked. -/

@[expose] public section
namespace TTOrder.Repair

open Finset Module Product

variable {I K : Type} [Fintype I] [DecidableEq I] [Field K] [Infinite K]
  {n : I → ℕ} {T : Tensor K n} {B Z J L R S : Finset I}
  {w u v : List I} {t : ℕ} {D F U V : Finset (Finset I)}
  {p : Pivot T (outer T L R S) Sᶜ (cutRank T S)}
  {A : Subalgebra K (Matrix (Fin (cutRank T S)) (Fin (cutRank T S)) K)}

set_option maxHeartbeats 900000 in
theorem bridge (ht : T ≠ 0) (hw : Witness T L R S) (hj : J ⊆ L)
    (hf : UniformFamily p.V (family T L R S) F A) (hd : D ⊆ F)
    (hu : U.card = spanningSize (finrank K A)) (hv : V.card = spanningSize (finrank K A))
    (hz : Z ∈ D) (hfz : Z ∉ U ∪ V) (h : Walk (cutRank T) 4 J (S \ Z) w)
    (hit : t ≤ w.length) (gap : Gap D U V B (cutAt J w t))
    (hi : Walk (cutRank T) 4 (cutAt J w t \ B) (cutAt J w t ∪ B) u)
    (hi' : Walk (cutRank T) 4 (cutAt J w t ∪ B) (cutAt J w t ∪ B ∪ Z) v) :
    Walk (cutRank T) 4 J S (spliceOrder w B t u v) := by
  obtain ⟨x,_⟩ := Function.ne_iff.mp ht
  have hb := gap.active
  have g₁ : {B} ⊆ F := singleton_subset_iff.mpr (hd hb)
  have g₂ : {B,Z} ⊆ F := insert_subset_iff.mpr ⟨hd hb,singleton_subset_iff.mpr (hd hz)⟩
  let X := hw.selectedGroup hf (gap.left.trans hd)
  let Y := hw.selectedGroup hf (gap.right.trans hd)
  let C := hw.selectedGroup hf g₁
  let E := hw.selectedGroup hf g₂
  have ex : X.axes = U.biUnion id := by simp [X,Group.axes,Witness.selectedGroup]
  have ey : Y.axes = V.biUnion id := by simp [Y,Group.axes,Witness.selectedGroup]
  have ec : C.axes = B := by simp [C,Group.axes,Witness.selectedGroup]
  have ee : E.axes = B ∪ Z := by simp [E,Group.axes,Witness.selectedGroup]
  have lx : X.xs.length = spanningSize (finrank K A) := (length_toList _).trans hu
  have ly : Y.xs.length = spanningSize (finrank K A) := (length_toList _).trans hv
  have hbs := block_subset hw.follows (hf.subset (hd hb))
  have hzs := block_subset hw.follows (hf.subset (hd hz))
  have final_eq : S \ Z ∪ E.axes = S := by
    rw [ee,← union_assoc, union_right_comm,sdiff_union_of_subset hzs,union_eq_left.mpr hbs]
  rw [← final_eq,← ec]
  refine Group.restore_gap (p := p)
    (P := J) (Y := S \ Z) (b := 4) (w := w) (u := u) (v := v) (t := t) X Y C E hf hw.bottom.2.2.le (cutRank_compl T S).le x lx ly h hit
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · rw [ex]
    exact biUnion_subset.mpr gap.before
  · rw [ey]
    exact (disjoint_biUnion_left ..).mpr gap.after
  · rw [ee,ex,disjoint_union_left]
    have gn := (gap.next hz hfz).1
    constructor
    · exact ((disjoint_biUnion_left ..).mpr gap.left_away).symm
    · exact ((disjoint_biUnion_left ..).mpr gn.left_away).symm
  · rw [ec,ey]
    exact ((disjoint_biUnion_left ..).mpr gap.right_away).symm
  · rw [ec]
    exact (subset_sdiff.mp (hj.trans (Window.erase_rank hw (hf.subset (hd hb))).1)).2
  · rw [ee,ec]
    intro i hi
    exact (mem_union.mp (mem_inter.mp hi).1).resolve_right (mem_sdiff.mp (mem_inter.mp hi).2).2
  · rw [ec,ee]
    exact subset_union_left
  · rwa [ec]
  · rwa [ec,ee,← union_assoc]

end TTOrder.Repair
