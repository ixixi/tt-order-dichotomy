module

public import TTOrder.Upper.Strong.Test

/-! The regular test in dimension two is an interval of the original
component. Both the test and its result can be reused by interior. -/

@[expose] public section
namespace TTOrder.Selection

open Module Product Finset

variable {I K : Type} [Fintype I] [DecidableEq I] [Field K]
  {n : I → ℕ} {T : Tensor K n} {L R S J B X Y : Finset I}
  {F H : Finset (Finset I)}

section General

variable {C D : Finset I} {k : ℕ} {A : Subalgebra K (Matrix (Fin k) (Fin k) K)}
  {p : Pivot T C D k}

/-- Here X and Y are the entire exterior parts of B. -/
structure RegularInterval (hf : UniformFamily p.V H F A) (B X Y : Finset I) : Prop where
  boundary : RankBoundary T 2 B X Y
  strong : StrongSide T 2 B
  interior : ∀ P ⊆ B, P.Nonempty → P ≠ B → 2 < cutRank T (X ∪ P)
  rank : ∀ P ⊆ B, test hf B .regular P = cutRank T (X ∪ P)

namespace RegularInterval

variable {hf : UniformFamily p.V H F A} (g : RegularInterval hf B X Y)
include g

/-- Each prefix is tested in the same order at the same rank. -/
theorem walk (b : ℕ) (w : List I) :
    Walk (test hf B .regular) b ∅ B w ↔ Walk (cutRank T) b X Yᶜ w := by
  have hx : X ⊆ Yᶜ := fun _ hi => mem_compl.mpr (disjoint_left.mp g.boundary.disjoint hi)
  have eq (he : w.toFinset = B) (t : ℕ) :
      test hf B .regular (cutAt ∅ w t) = cutRank T (cutAt X w t) := by
    simp only [cutAt,empty_union]
    apply g.rank
    rw [← he]
    exact fun _ hi => List.mem_toFinset.mpr
      ((List.take_sublist t w).subset (List.mem_toFinset.mp hi))
  constructor
  · intro h
    have he : w.toFinset = B := by simpa using h.2.2.1
    exact ⟨hx,h.2.1,he.trans g.boundary.diff.symm,
      fun t ht => (eq he t).symm.trans_le (h.2.2.2 t ht)⟩
  intro h
  have he := h.2.2.1.trans g.boundary.diff
  exact ⟨empty_subset _,h.2.1,by simpa using he,
    fun t ht => (eq he t).trans_le (h.2.2.2 t ht)⟩

theorem internal (w : List I) :
    Internal hf B .regular w ↔ Walk (cutRank T) 4 X Yᶜ w := g.walk 4 w

theorem viable :
    Viable hf B .regular ↔ Reach (cutRank T) 4 X Yᶜ := by
  constructor
  · rintro ⟨_,w,hw⟩
    exact ⟨w,(g.internal w).mp hw⟩
  rintro ⟨w,hw⟩
  exact ⟨trivial,w,(g.internal w).mpr hw⟩

/-- A cached interval may use the opposite orientation. The same choice
of orientation works for every successful order and every width. -/
theorem reuse {X' Y' : Finset I} (g' : RankBoundary T 2 B X' Y')
    (hs : ∀ i j, SameComponent T i j) :
    (∀ b w, Walk (cutRank T) b X' Y'ᶜ w → Walk (test hf B .regular) b ∅ B w) ∨
    (∀ b w, Walk (cutRank T) b X' Y'ᶜ w → Walk (test hf B .regular) b ∅ B w.reverse) := by
  apply (g'.transport g.boundary (linked_two hs)).imp
  · exact fun h b w hw => (g.walk b w).mpr (h b w hw)
  exact fun h b w hw => (g.walk b w.reverse).mpr (h b w hw)

theorem cached {X' Y' : Finset I} (g' : RankBoundary T 2 B X' Y')
    (hs : ∀ i j, SameComponent T i j) :
    Viable hf B .regular ↔ Reach (cutRank T) 4 X' Y'ᶜ :=
  g.viable.trans (aligned_boundary g.boundary g' (linked_two hs))

end RegularInterval

end General

variable [Infinite K] {p : Pivot T (outer T L R S) Sᶜ (cutRank T S)}
  {A : Subalgebra K (Matrix (Fin (cutRank T S)) (Fin (cutRank T S)) K)}

/-- The interval can use any selected block distinct from B as its left
boundary. The family size supplies a third block to freeze on the right. -/
theorem regular_interval_at (hw : Witness T L R S) (ht : T ≠ 0)
    (hs : ∀ i j, SameComponent T i j)
    (hf : UniformFamily p.V (family T L R S) F A) (h₂ : finrank K A = 2)
    (hb : B ∈ F) (hx : X ∈ F) (hxb : X ≠ B) :
    RegularInterval hf B X (X ∪ B)ᶜ := by
  have hc : 1 < (F.erase B).card := by
    have he := card_erase_add_one hb
    rw [hf.card,h₂,show familySize 2 = 15 from rfl] at he
    omega
  obtain ⟨Z,hz,hzx⟩ := exists_mem_ne hc X
  obtain ⟨hzb,hz⟩ := mem_erase.mp hz
  have hd : Disjoint Z (X ∪ B) := disjoint_union_right.mpr
    ⟨blocks_disjoint (hf.subset hz) (hf.subset hx) hzx,
      blocks_disjoint (hf.subset hz) (hf.subset hb) hzb⟩
  have hr : (X ∪ B)ᶜ.Nonempty := (block_nonempty (hf.subset hz)).mono
    (fun _ hi => mem_compl.mpr (disjoint_left.mp hd hi))
  have g := selected_boundary hw ht hf h₂ hb hx hxb hr
  have he : cutRank T B = 2 := le_antisymm (selected_rank_le hw hf h₂ hb)
    ((linked_two hs (block_nonempty (hf.subset hb)) g.left g.apart.symm).trans
      (partialRank_sound T (Subset.refl B) g.apart.symm))
  have hi := fun P hp => selected_interior hw ht hf h₂ hb hx hz g.apart hd (P := P) hp
  exact ⟨g,strong_side g (linked_two hs) (block_nonempty (hf.subset hb)) he hi,
    hi,fun _ hp => regular_cut hw ht hf h₂ hb hx hz g.apart hd hp⟩

theorem regular_interval (hw : Witness T L R S) (ht : T ≠ 0)
    (hs : ∀ i j, SameComponent T i j)
    (hf : UniformFamily p.V (family T L R S) F A) (h₂ : finrank K A = 2)
    (hb : B ∈ F) : ∃ X Y, X ∈ F ∧ RegularInterval hf B X Y := by
  have hc : 1 < F.card := by rw [hf.card,h₂]; decide
  obtain ⟨X,hx,hxb⟩ := exists_mem_ne hc B
  exact ⟨X,_,hx,regular_interval_at hw ht hs hf h₂ hb hx hxb⟩

/-- The recursive call on the new interval has strictly smaller interior. -/
theorem regular_smaller (hw : Witness T L R S) (hj : J ⊆ L)
    (hf : UniformFamily p.V (family T L R S) F A) (hb : B ∈ F) (hx : X ∈ F)
    (g : RegularInterval hf B X Y) :
    (Yᶜ \ X).card < (S \ J).card := by
  have sub (E) (he : E ∈ F) : E ⊆ S \ J :=
    subset_sdiff.mpr ⟨block_subset hw.follows (hf.subset he),
      (core_disjoint (hf.subset he)).symm.mono_right (hj.trans hw.bottom.1)⟩
  rw [g.boundary.diff]
  obtain ⟨i,hi⟩ := g.boundary.left
  exact card_lt_card ⟨sub B hb,fun h => disjoint_left.mp g.boundary.apart hi (h (sub X hx hi))⟩

end TTOrder.Selection
