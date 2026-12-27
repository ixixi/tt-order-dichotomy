module

public import TTOrder.Upper.Sides.Reuse

/-! Count both orientations of strong sides by keeping a reference axis
outside. A maximal proper member separates two smaller laminar families. -/

@[expose] public section
namespace TTOrder

variable {I K : Type} [DecidableEq I]

open Finset

theorem laminar_bound (A : Finset I) (H : Finset (Finset I)) (ha : A.Nonempty)
    (h : ∀ X ∈ H, X.Nonempty ∧ X ⊆ A)
    (hl : ∀ X ∈ H, ∀ Y ∈ H, X ⊆ Y ∨ Y ⊆ X ∨ Disjoint X Y) :
    H.card + 1 ≤ 2 * A.card := by
  by_cases he : (H.erase A).Nonempty
  · obtain ⟨B,hb,hmax⟩ := exists_max_image (H.erase A) Finset.card he
    obtain ⟨hne,hB⟩ := mem_erase.mp hb
    obtain ⟨hb0,hsub⟩ := h _ hB
    have hs : B ⊂ A := ⟨hsub, fun hw => hne (Subset.antisymm hsub hw)⟩
    have hlt := card_lt_card hs
    have hc := card_sdiff_of_subset hsub
    have hp := card_pos.mpr hb0
    have hlt' : (A \ B).card < A.card := by omega
    let inside (Y : Finset I) := H.filter fun X => X ⊆ Y
    have hi (Y : Finset I) (X : Finset I) (hx : X ∈ inside Y) :
        X.Nonempty ∧ X ⊆ Y :=
      ⟨(h _ (mem_filter.mp hx).1).1,(mem_filter.mp hx).2⟩
    have hj (Y : Finset I) (X : Finset I) (hx : X ∈ inside Y)
        (Z : Finset I) (hz : Z ∈ inside Y) : X ⊆ Z ∨ Z ⊆ X ∨ Disjoint X Z :=
      hl X (mem_filter.mp hx).1 Z (mem_filter.mp hz).1
    have h₁ := laminar_bound B (inside B) hb0 (hi _) (hj _)
    have h₂ := laminar_bound (A \ B) (inside (A \ B)) (card_pos.mp (by omega)) (hi _) (hj _)
    have cover : H ⊆ insert A (inside B ∪ inside (A \ B)) := by
      intro X hx
      by_cases heq : X = A
      · exact mem_insert.mpr (.inl heq)
      refine mem_insert.mpr (.inr (mem_union.mpr ?_))
      rcases hl X hx B hB with hs | hs | hs
      · exact .inl (mem_filter.mpr ⟨hx,hs⟩)
      · have heq' := eq_of_subset_of_card_le hs (hmax X (mem_erase.mpr ⟨heq,hx⟩))
        exact .inl (mem_filter.mpr ⟨hx,heq' ▸ Subset.refl X⟩)
      · exact .inr (mem_filter.mpr ⟨hx,subset_sdiff.mpr ⟨(h X hx).2,hs⟩⟩)
    have hu := (card_le_card cover).trans (card_insert_le _ _)
    have hv := card_union_le (inside B) (inside (A \ B))
    omega
  · have hsub : H ⊆ {A} := by
      intro X hx
      exact mem_singleton.mpr (by
        by_contra hne
        exact he ⟨X,mem_erase.mpr ⟨hne,hx⟩⟩)
    have hh := card_le_card hsub
    rw [card_singleton] at hh
    have hp := card_pos.mpr ha
    omega
termination_by A.card

variable [Fintype I] [Field K] {n : I → ℕ} {T : Tensor K n} {k : ℕ} {X Y : Finset I}

theorem StrongSide.flip (h : StrongSide T k X) : StrongSide T k Xᶜ := by
  refine ⟨h.2.1,by rw [compl_compl]; exact h.1,(cutRank_compl T X).trans h.2.2.1,?_⟩
  rw [compl_compl]
  exact fun Z hz ho hi => h.2.2.2 Z hz hi ho

theorem StrongSide.nested (h : StrongSide T k X) (g : StrongSide T k Y)
    (a : I) (hx : a ∉ X) (hy : a ∉ Y) : X ⊆ Y ∨ Y ⊆ X ∨ Disjoint X Y := by
  by_contra! hneg
  obtain ⟨i,hi,hj⟩ := not_subset.mp hneg.1
  obtain ⟨j,hj',hi'⟩ := not_subset.mp hneg.2.1
  obtain ⟨z,hz,hz'⟩ := not_disjoint_iff.mp hneg.2.2
  exact h.2.2.2 Y g.2.2.1.le ⟨⟨z,mem_inter.mpr ⟨hz,hz'⟩⟩,
    ⟨i,mem_inter.mpr ⟨hi,mem_compl.mpr hj⟩⟩⟩
    ⟨⟨j,mem_inter.mpr ⟨mem_compl.mpr hi',hj'⟩⟩,
      ⟨a,mem_inter.mpr ⟨mem_compl.mpr hx,mem_compl.mpr hy⟩⟩⟩

theorem strong_count (H : Finset (Finset I)) (h : ∀ X ∈ H, StrongSide T k X) :
    H.card ≤ 4 * Fintype.card I - 6 := by
  by_cases he : H.Nonempty
  · obtain ⟨X,hX⟩ := he
    obtain ⟨a,ha⟩ := (h _ hX).1
    obtain ⟨b,hb⟩ := (h _ hX).2.1
    have hne : b ≠ a := by rintro rfl; exact mem_compl.mp hb ha
    let A := (univ : Finset I).erase a
    let P := (H ∪ H.image (fun X => Xᶜ)).filter (fun X => a ∉ X)
    have hp (Y) (hy : Y ∈ P) : StrongSide T k Y ∧ a ∉ Y := by
      obtain ⟨hm,hn⟩ := mem_filter.mp hy
      refine ⟨?_,hn⟩
      rcases mem_union.mp hm with h1|h2
      · exact h _ h1
      · obtain ⟨Z,hZ,rfl⟩ := mem_image.mp h2
        exact (h _ hZ).flip
    have h0 : A.Nonempty := ⟨b,mem_erase.mpr ⟨hne,mem_univ b⟩⟩
    have u := laminar_bound A P h0 (fun Y hy => ⟨(hp Y hy).1.1,fun i hi =>
      mem_erase.mpr ⟨by rintro rfl; exact (hp Y hy).2 hi,mem_univ _⟩⟩)
      (fun Y hy Z hz => (hp Y hy).1.nested (hp Z hz).1 a (hp _ hy).2 (hp _ hz).2)
    have v : H ⊆ P ∪ P.image (fun X => Xᶜ) := by
      intro Y hy
      by_cases hc : a ∈ Y
      · exact mem_union.mpr (.inr (mem_image.mpr ⟨Yᶜ,mem_filter.mpr
          ⟨mem_union.mpr (.inr (mem_image.mpr ⟨Y,hy,rfl⟩)),fun hm => mem_compl.mp hm hc⟩,
          compl_compl Y⟩))
      · exact mem_union.mpr (.inl (mem_filter.mpr ⟨mem_union.mpr (.inl hy),hc⟩))
    have w := ((card_le_card v).trans (card_union_le _ _)).trans (Nat.add_le_add_left card_image_le _)
    simp only [A,card_erase_of_mem (mem_univ a),card_univ] at u
    omega
  · simp [not_nonempty_iff_eq_empty.mp he]

end TTOrder
