module

public import TTOrder.Upper.Sides.Strong

/-! Transport an entire walk between two rank-minimizing exterior
partitions. The proof uses only the two projection inequalities. -/

@[expose] public section
namespace TTOrder

variable {I K : Type} [Fintype I] [DecidableEq I] [Field K] {n : I → ℕ}
  {T : Tensor K n} {B L R L' R' Q : Finset I} {k b : ℕ} {w : List I}

namespace RankBoundary

variable (g : RankBoundary T k B L R) (g' : RankBoundary T k B L' R')

include g in
theorem crossing_exterior : CutsBoth L Bᶜ := by
  rw [CutsBoth,← g.outside]
  exact ⟨g.left.mono fun _ h => Finset.mem_inter.mpr ⟨Finset.mem_union_left _ h,h⟩,
    g.right.mono fun _ h => Finset.mem_inter.mpr ⟨Finset.mem_union_right _ h,
      Finset.mem_compl.mpr (Finset.disjoint_right.mp g.disjoint h)⟩⟩

include g g' in
theorem align :
    ((L ∩ L').Nonempty ∧ (R ∩ R').Nonempty) ∨
    ((L ∩ R').Nonempty ∧ (R ∩ L').Nonempty) := by
  have e : R ∩ L'ᶜ = R ∩ R' := by
    ext i
    have h : i ∈ R → i ∉ B := fun hi => Finset.disjoint_left.mp g.reverse.apart hi
    simp only [g'.rest, Finset.mem_inter,Finset.mem_compl,Finset.mem_union]
    tauto
  have f : L ∩ L'ᶜ = L ∩ R' := by
    ext i
    have h : i ∈ L → i ∉ B := fun hi => Finset.disjoint_left.mp g.apart hi
    simp only [g'.rest, Finset.mem_inter,Finset.mem_compl,Finset.mem_union]
    tauto
  simpa only [e,f] using g.orient g'.crossing_exterior

include g g' in
theorem align_le (h : LinkedAt T k) (hl : (L ∩ L').Nonempty) (hr : (R ∩ R').Nonempty)
    (hq : Q ⊆ B) : cutRank T (L ∪ Q) ≤ cutRank T (L' ∪ Q) := by
  have hx : (L ∩ (L' ∪ Q)).Nonempty := hl.mono (Finset.inter_subset_inter
    (Finset.Subset.refl _) Finset.subset_union_left)
  have hy : (R ∩ (L' ∪ Q)ᶜ).Nonempty := by
    apply hr.mono
    rw [g'.rest]
    exact Finset.inter_subset_inter (Finset.Subset.refl _)
      (compl_le_compl (Finset.union_subset_union (Finset.Subset.refl _) hq))
  have he : (L' ∪ Q) ∩ B = Q := by
    rw [Finset.union_inter_distrib_right,Finset.disjoint_iff_inter_eq_empty.mp g'.apart,
      Finset.empty_union,Finset.inter_eq_left.mpr hq]
  simpa only [he] using g.clamp h hx hy

include g g' in
theorem align_rank (h : LinkedAt T k) (hl : (L ∩ L').Nonempty) (hr : (R ∩ R').Nonempty)
    (hq : Q ⊆ B) : cutRank T (L ∪ Q) = cutRank T (L' ∪ Q) :=
  le_antisymm (g.align_le g' h hl hr hq)
    (g'.align_le g h (by rwa [Finset.inter_comm]) (by rwa [Finset.inter_comm]) hq)

include g in
theorem diff : Rᶜ \ L = B := by
  rw [g.rest,compl_compl]
  ext i
  have h : i ∈ L → i ∉ B := fun hi => Finset.disjoint_left.mp g.apart hi
  simp only [Finset.mem_sdiff,Finset.mem_union]
  tauto

include g g' in
theorem move (h : LinkedAt T k) (hl : (L ∩ L').Nonempty) (hr : (R ∩ R').Nonempty)
    (hw : Walk (cutRank T) b L Rᶜ w) : Walk (cutRank T) b L' R'ᶜ w := by
  refine ⟨fun _ hi => Finset.mem_compl.mpr (Finset.disjoint_left.mp g'.disjoint hi),
    hw.2.1,hw.2.2.1.trans (g.diff.trans g'.diff.symm),?_⟩
  intro t ht
  have hq : (w.take t).toFinset ⊆ B := by
    rw [← g.diff,← hw.2.2.1]
    exact fun _ hi => List.mem_toFinset.mpr
      ((List.take_sublist t w).subset (List.mem_toFinset.mp hi))
  exact (g.align_rank g' h hl hr hq).symm.trans_le (hw.2.2.2 t ht)

include g g' in
theorem transport (h : LinkedAt T k) :
    (∀ b w, Walk (cutRank T) b L Rᶜ w → Walk (cutRank T) b L' R'ᶜ w) ∨
    (∀ b w, Walk (cutRank T) b L Rᶜ w → Walk (cutRank T) b L' R'ᶜ w.reverse) := by
  rcases g.align g' with ⟨hl,hr⟩ | ⟨hl,hr⟩
  · exact .inl fun _ _ hw => g.move g' h hl hr hw
  · refine .inr fun _ _ hw => ?_
    simpa only [compl_compl] using
      walk_reverse (g.move g'.reverse h hl hr hw) (cutRank_compl T)

end RankBoundary

theorem aligned_boundary (g : RankBoundary T k B L R) (g' : RankBoundary T k B L' R')
    (h : LinkedAt T k) : Reach (cutRank T) b L Rᶜ ↔ Reach (cutRank T) b L' R'ᶜ := by
  constructor
  · rintro ⟨w,hw⟩
    rcases g.transport g' h with h | h <;> exact ⟨_,h b w hw⟩
  · rintro ⟨w,hw⟩
    rcases g'.transport g h with h | h <;> exact ⟨_,h b w hw⟩

end TTOrder
