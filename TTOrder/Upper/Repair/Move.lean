module

public import TTOrder.Algebra.Module
public import TTOrder.Upper.Repair.Path

/-! A group which spans the algebra at the insertion gap also supplies
the needed absorption at every earlier or every later cut. -/

@[expose] public section
namespace TTOrder.Product.Group

open Module Finset

variable {I K : Type} [Fintype I] [DecidableEq I] [Field K] {n : I → ℕ}
  {T : Tensor K n} {C D Q : Finset I} {k : ℕ} {F J : Finset (Finset I)}
  {S : Subalgebra K (Matrix (Fin k) (Fin k) K)} {p : Pivot T C D k}

def empty : Group T C D k J := ⟨[],by simp,by simp,by simp,by simp⟩

omit [Fintype I] in
@[simp] theorem empty_axes : (empty (T := T) (C := C) (D := D) (k := k) (J := J)).axes = ∅ :=
  by simp [axes,empty]

theorem move_left (U G : Group T C D k J) (h : UniformFamily p.V F J S)
    (hc : cutRank T C ≤ k) (hd : cutRank T D ≤ k) (a : Coord n)
    (hu : U.xs.length = spanningSize (finrank K S)) (hl : U.axes ⊆ Q)
    (hg : Disjoint G.axes U.axes) :
    cutRank T (Q ∪ G.axes) ≤ cutRank T Q := by
  let w : Placement T C D k J (Q ∪ G.axes) :=
    ⟨U,empty,G,hl.trans subset_union_left,by simp,hg,by simp⟩
  rw [w.absorb_left_rank h hc hd a hu subset_union_right]
  apply contracted_rank_le
  · intro i hi
    obtain ⟨h₁,h₂⟩ := mem_sdiff.mp hi
    exact (mem_union.mp h₁).resolve_right h₂
  · exact disjoint_left.mpr fun _ hi hj =>
      mem_compl.mp (mem_sdiff.mp hj).1 (mem_union_left _ hi)

theorem move_right (V G : Group T C D k J) (h : UniformFamily p.V F J S)
    (hc : cutRank T C ≤ k) (hd : cutRank T D ≤ k) (a : Coord n)
    (hv : V.xs.length = spanningSize (finrank K S)) (hr : Disjoint V.axes Q)
    (hg : Disjoint G.axes V.axes) :
    cutRank T (Q \ G.axes) ≤ cutRank T Q := by
  let w : Placement T C D k J (Q \ G.axes) :=
    ⟨empty,V,G,by simp,hr.mono_right sdiff_subset,by simp,hg⟩
  have e : Disjoint w.opened.axes (Q \ G.axes) :=
    disjoint_left.mpr fun _ hi hj => (mem_sdiff.mp hj).2 hi
  rw [w.absorb_right_rank h hc hd a hv e]
  apply contracted_rank_le _ _ _ (sdiff_subset.trans sdiff_subset)
  exact disjoint_left.mpr fun _ hi hj =>
    mem_compl.mp (mem_sdiff.mp hj).1 (mem_sdiff.mpr ⟨hi,(mem_sdiff.mp hj).2⟩)

open Repair in
theorem restore_gap (U V B E : Group T C D k J) (h : UniformFamily p.V F J S)
    (hc : cutRank T C ≤ k) (hd : cutRank T D ≤ k) (a : Coord n)
    (hu : U.xs.length = spanningSize (finrank K S))
    (hv : V.xs.length = spanningSize (finrank K S))
    {P Y : Finset I} {w u v : List I} {t b : ℕ}
    (hw : Walk (cutRank T) b P Y w) (ht : t ≤ w.length)
    (hl : U.axes ⊆ cutAt P w t) (hr : Disjoint V.axes (cutAt P w t))
    (hdl : Disjoint E.axes U.axes) (hdr : Disjoint B.axes V.axes)
    (hp : Disjoint P B.axes) (he : E.axes ∩ Y ⊆ B.axes) (hb : B.axes ⊆ E.axes)
    (hi : Walk (cutRank T) b (cutAt P w t \ B.axes) (cutAt P w t ∪ B.axes) u)
    (hi' : Walk (cutRank T) b (cutAt P w t ∪ B.axes) (cutAt P w t ∪ E.axes) v) :
    Walk (cutRank T) b P (Y ∪ E.axes) (spliceOrder w B.axes t u v) := by
  refine restore hw ht hp he hb ?_ ?_ hi hi'
  · intro i hit
    exact (V.move_right B h hc hd a hv (hr.mono_right (prefix_mono hit)) hdr).trans
      (hw.2.2.2 i (hit.trans ht))
  · intro i hti hiw
    exact (U.move_left E h hc hd a hu (hl.trans (prefix_mono hti)) hdl).trans (hw.2.2.2 i hiw)

end TTOrder.Product.Group
