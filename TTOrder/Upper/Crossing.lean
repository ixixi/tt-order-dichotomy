module

public import TTOrder.Upper.Crossing.Cuts
public import TTOrder.Upper.High.Rules

/-! A crossing inequality at an arbitrary pivot rank. Only a single
product evaluation of the common cut is needed. -/

@[expose] public section
namespace TTOrder

open Crossing

variable {I K : Type} [Fintype I] [DecidableEq I] [Field K] {n : I → ℕ}
  {T : Tensor K n} {J G X Y : Finset I} {k : ℕ}

/-- At a cut attaining the guaranteed lower bound, taking a union with a
second cut does not raise its rank. The second inequality permits one
extra dimension on each of the two cuts. -/
theorem crossing_at_rank (hk : k ≤ partialRank T (X ∩ Y) (X ∪ Y)ᶜ) :
    (cutRank T X ≤ k → cutRank T (X ∪ Y) ≤ cutRank T Y ∧
      (cutRank T (X ∪ Y) = cutRank T Y → cutRank T (X ∩ Y) = k)) ∧
    (cutRank T X ≤ k+1 → cutRank T Y ≤ k+1 → k < cutRank T (X ∩ Y) →
      cutRank T (X ∪ Y) ≤ k+1) := by
  obtain ⟨z,hz⟩ := partialRank_attained T (separate X Y)
  let E := crossingArray T X Y z
  have hc : k ≤ (corner E none none).rank := hk.trans_eq hz.symm
  have hu : Disjoint X (X ∪ Y)ᶜ := disjoint_compl_right.mono_left Finset.subset_union_left
  have hv : Disjoint Y (X ∪ Y)ᶜ := disjoint_compl_right.mono_left Finset.subset_union_right
  have hp : (front E).rank ≤ cutRank T X :=
    bundle_front T _ z Finset.inter_subset_left hu Finset.sdiff_subset
      (Finset.disjoint_left.mpr fun _ hx hy => (Finset.mem_sdiff.mp hy).2 hx)
  have hq : (front (turn E)).rank ≤ cutRank T Y := by
    unfold E crossingArray
    rw [turn_bundle T _ z (show Disjoint (X \ Y) (Y \ X) from
      Finset.disjoint_left.mpr fun _ hx hy => (Finset.mem_sdiff.mp hy).2
        (Finset.mem_sdiff.mp hx).1)]
    exact bundle_front T _ z Finset.inter_subset_right hv Finset.sdiff_subset
      (Finset.disjoint_left.mpr fun _ hy hx => (Finset.mem_sdiff.mp hx).2 hy)
  have hi : cutRank T (X ∩ Y) ≤ (inside E).rank := inside_cut T X Y z
  have ho : cutRank T (X ∪ Y) ≤ (outside E).rank := outside_cut T X Y z
  constructor
  · intro h
    obtain ⟨h₁,h₂⟩ := crossing_tight hc (hp.trans h)
    refine ⟨ho.trans (h₁.trans hq),fun he => le_antisymm (hi.trans (h₂ ?_)) ?_⟩
    · exact hq.trans (he.symm.trans_le ho)
    · exact hk.trans (partialRank_sound T (Finset.Subset.refl _) (separate X Y))
  · exact fun hx hy hb => ho.trans
      (crossing_bound hc (hp.trans hx) (hq.trans hy) (hb.trans_le hi))

theorem high_crossing (h : 3 ≤ partialRank T J Gᶜ) :
    HighRules (cutRank T) J G := by
  constructor
  · exact fun X hj hg => h.trans (partialRank_sound T hj (disjoint_compl_right.mono_left hg))
  · rintro X Y ⟨hj,hx⟩ ⟨hj',hy⟩ hp hq
    have he : 3 ≤ partialRank T (X ∩ Y) (X ∪ Y)ᶜ :=
      h.trans (partialRank_mono T (separate X Y) (Finset.subset_inter hj hj')
        (compl_le_compl (Finset.union_subset hx hy)))
    obtain ⟨h1,h2⟩ := crossing_at_rank he
    exact ⟨fun e => h1 e.le,h2 hp hq⟩

theorem high_crossing_map {F : Type} [Field F] (φ : K →+* F)
    (h : 3 ≤ partialRank (fun a => φ (T a)) J Gᶜ) :
    HighRules (cutRank T) J G := by
  have h' := high_crossing h
  rwa [show cutRank (fun a => φ (T a)) = cutRank T from funext (fun S => cutRank_map T S φ)] at h'

end TTOrder
