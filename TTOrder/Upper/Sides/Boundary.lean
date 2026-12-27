module

public import TTOrder.Upper.Components

/-! Align two exterior partitions. Intersecting and taking a union with
a minimum-rank boundary can only decrease rank, provided the opposite
exterior pieces meet. -/

@[expose] public section
namespace TTOrder

variable {I K : Type} [Fintype I] [DecidableEq I] [Field K] {n : I → ℕ}
  {T : Tensor K n} {B L R P X Y : Finset I} {k : ℕ}

/-- Every pair of nonempty disjoint groups sees at least k dimensions. -/
def LinkedAt (T : Tensor K n) (k : ℕ) : Prop :=
  ∀ {X Y : Finset I}, X.Nonempty → Y.Nonempty → Disjoint X Y → k ≤ partialRank T X Y

theorem linked_two (h : ∀ i j, SameComponent T i j) : LinkedAt T 2 := by
  rintro X Y ⟨i,hi⟩ ⟨j,hj⟩ hd
  have he : i ≠ j := by rintro rfl; exact Finset.disjoint_left.mp hd hi hj
  exact ((h i j).resolve_left he).trans (partialRank_mono T hd
    (Finset.singleton_subset_iff.mpr hi) (Finset.singleton_subset_iff.mpr hj))

theorem LinkedAt.inter_le (h : LinkedAt T k) (hx : X.Nonempty) (hr : cutRank T X ≤ k)
    (hy : (Xᶜ ∩ Yᶜ).Nonempty) : cutRank T (Y ∩ X) ≤ cutRank T Y := by
  have hxy : (X ∪ Y)ᶜ.Nonempty := by simpa only [compl_sup] using hy
  have hs : X ⊆ X ∪ Y := Finset.subset_union_left
  have hd : Disjoint X (X ∪ Y)ᶜ := disjoint_compl_right.mono_left hs
  have he := le_antisymm (partialRank_sound T (Finset.Subset.refl X) hd)
    (hr.trans (h hx hxy hd))
  rw [partialRank, dite_eq_left hd] at he
  obtain ⟨z,hz⟩ := evaluationRank_attained T hd
  exact project_rank hs Finset.subset_union_right z (hz.trans he)

theorem LinkedAt.union_le (h : LinkedAt T k) (hx : Xᶜ.Nonempty) (hr : cutRank T X ≤ k)
    (hy : (X ∩ Y).Nonempty) : cutRank T (Y ∪ X) ≤ cutRank T Y := by
  have h' := h.inter_le (X := Xᶜ) (Y := Yᶜ) hx ((cutRank_compl T X).trans_le hr)
    (by simpa only [compl_compl])
  rw [← cutRank_compl T (Y ∪ X),compl_sup,← cutRank_compl T Y]
  exact h'

/-- L and R are the two nonempty exterior groups of B. -/
structure RankBoundary (T : Tensor K n) (k : ℕ) (B L R : Finset I) : Prop where
  left : L.Nonempty
  right : R.Nonempty
  apart : Disjoint L B
  rest : R = (L ∪ B)ᶜ
  left_rank : cutRank T L ≤ k
  right_rank : cutRank T R ≤ k

namespace RankBoundary
variable (g : RankBoundary T k B L R)
include g

theorem rest' : L = (R ∪ B)ᶜ := by
  ext i
  have he : i ∈ L → i ∉ B := fun hi => Finset.disjoint_left.mp g.apart hi
  simp only [g.rest,Finset.mem_compl,Finset.mem_union]
  tauto

theorem reverse : RankBoundary T k B R L :=
  ⟨g.right,g.left,Finset.disjoint_left.mpr fun _ h hb =>
    Finset.mem_compl.mp (g.rest ▸ h) (Finset.mem_union_right _ hb),
    g.rest',g.right_rank,g.left_rank⟩

theorem disjoint : Disjoint L R := by
  rw [g.rest]
  exact disjoint_compl_right.mono_left Finset.subset_union_left

theorem outside : L ∪ R = Bᶜ := by
  ext i
  have he : i ∈ L → i ∉ B := fun hi => Finset.disjoint_left.mp g.apart hi
  simp only [g.rest,Finset.mem_compl,Finset.mem_union]
  tauto

/-- Move a cut to the prescribed exterior, keeping its interior unchanged. -/
theorem clamp (h : LinkedAt T k) (hl : (L ∩ X).Nonempty) (hr : (R ∩ Xᶜ).Nonempty) :
    cutRank T (L ∪ (X ∩ B)) ≤ cutRank T X := by
  have hl' : Lᶜ.Nonempty := g.right.mono
    (fun _ hi => Finset.mem_compl.mpr (Finset.disjoint_right.mp g.disjoint hi))
  have h₁ := h.union_le hl' g.left_rank hl
  have h₂ : (Rᶜᶜ ∩ (X ∪ L)ᶜ).Nonempty := by
    obtain ⟨i,hi⟩ := hr
    obtain ⟨hir,hix⟩ := Finset.mem_inter.mp hi
    rw [compl_compl]
    exact ⟨i, Finset.mem_inter.mpr ⟨hir,Finset.mem_compl.mpr (fun hx =>
      Finset.disjoint_right.mp g.disjoint hir
        ((Finset.mem_union.mp hx).resolve_left (Finset.mem_compl.mp hix)))⟩⟩
  have h₃ := h.inter_le (X := Rᶜ) (Y := X ∪ L)
    (g.left.mono fun _ hi => Finset.mem_compl.mpr (Finset.disjoint_left.mp g.disjoint hi))
    ((cutRank_compl T R).trans_le g.right_rank) h₂
  have he : (X ∪ L) ∩ Rᶜ = L ∪ (X ∩ B) := by
    rw [g.rest,compl_compl]
    ext i
    simp only [Finset.mem_inter,Finset.mem_union]
    tauto
  rw [he] at h₃
  exact h₃.trans h₁

end RankBoundary
end TTOrder
