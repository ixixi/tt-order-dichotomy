module

public import TTOrder.Algebra.Product.Cube

/-! A bounded number of axis names suffices to specify a branching cut.
This counts possible states, independently of how witnesses are chosen. -/

@[expose] public section
namespace TTOrder.Count
open Finset Product

variable {I : Type} [DecidableEq I] [Fintype I] {m : ℕ}

noncomputable def names (v : Fin m → Option I) : Finset I :=
  univ.filter fun i => some i ∈ univ.image v

theorem names_onto {S : Finset I} (h : S.card ≤ m) :
    ∃ v : Fin m → Option I, names v = S := by
  let v : Fin m → Option I := fun j =>
    if hj : j.val < S.card then some (S.equivFin.symm ⟨j.val,hj⟩).val else none
  refine ⟨v,?_⟩
  ext i
  simp only [names,mem_filter,mem_univ,true_and,mem_image]
  constructor
  · rintro ⟨j,hj⟩
    dsimp [v] at hj
    split at hj
    · exact Option.some.inj hj ▸ (S.equivFin.symm _).property
    · contradiction
  · intro hi
    let j := S.equivFin ⟨i,hi⟩
    refine ⟨Fin.castLE h j,?_⟩
    change (if hj : j.val < S.card then some (S.equivFin.symm ⟨j.val,hj⟩).val else none) = _
    rw [dite_eq_left j.isLt]
    simp [j]

variable {h : Test I} {L R S : Finset I}

theorem representatives (hs : Follows h L R S) :
    ∃ U : Finset I, U.card ≤ (blocks h L R S).card ∧
      ∀ i, i ∈ S ↔ Forced h L R i ∨ ∃ j ∈ U, Requires h L R j i := by
  let B := blocks h L R S
  let rep (x : ↥B) := (block_nonempty x.property).choose
  have hm (x : ↥B) : rep x ∈ x.val := (block_nonempty x.property).choose_spec
  refine ⟨B.attach.image rep,card_image_le.trans card_attach.le,?_⟩
  intro i
  constructor
  · intro hi
    rcases (maximal_cover hs i).mp hi with hf|⟨j,hj,hr⟩
    · exact .inl hf
    let x : ↥B := ⟨part h L R j,mem_blocks.mpr ⟨j,hj,rfl⟩⟩
    exact .inr ⟨rep x,mem_image.mpr ⟨x,mem_attach _ _,rfl⟩,
      (mem_part.mp (hm x : rep x ∈ part h L R j)).1.trans hr⟩
  · rintro (hf|⟨u,hu,hr⟩)
    · exact hs.forced_mem hf
    obtain ⟨x,_,rfl⟩ := mem_image.mp hu
    exact hs.requires_mem (block_subset hs x.property (hm x)) hr

abbrev Code (I : Type) (a b m : ℕ) :=
  (Fin a → Option I) × (Fin b → Option I) × (Fin m → Option I)

noncomputable def decode (h : Test I) (J H : Finset I) {a b m : ℕ}
    (c : Code I a b m) : Finset I := by
  classical
  let L := J ∪ names c.1
  let R := H ∪ names c.2.1
  exact univ.filter fun i => Forced h L R i ∨ ∃ j ∈ names c.2.2, Requires h L R j i

theorem encode {J H : Finset I} {a b : ℕ}
    (hs : Follows h L R S) (hj : J ⊆ L) (hh : H ⊆ R)
    (hl : L.card ≤ J.card + a) (hr : R.card ≤ H.card + b)
    (hm : (blocks h L R S).card ≤ m) :
    ∃ c : Code I a b m, decode h J H c = S := by
  classical
  obtain ⟨l,el⟩ := names_onto (show (L \ J).card ≤ a by rw [card_sdiff_of_subset hj]; omega)
  obtain ⟨r,er⟩ := names_onto (show (R \ H).card ≤ b by rw [card_sdiff_of_subset hh]; omega)
  obtain ⟨U,hu,hu'⟩ := representatives hs
  obtain ⟨u,eu⟩ := names_onto (hu.trans hm)
  refine ⟨(l,r,u),?_⟩
  ext i
  simp only [decode,mem_filter,mem_univ,true_and,el,er,eu,
    union_sdiff_of_subset hj,union_sdiff_of_subset hh,hu']

theorem cuts_bound (h : Test I) (J H : Finset I) (a b m : ℕ) (C : Finset (Finset I))
    (hc : ∀ S ∈ C, ∃ L R, Follows h L R S ∧ J ⊆ L ∧ H ⊆ R ∧
      L.card ≤ J.card + a ∧ R.card ≤ H.card + b ∧ (blocks h L R S).card ≤ m) :
    C.card ≤ (Fintype.card I + 1) ^ (a + b + m) := by
  have hs : C ⊆ (univ : Finset (Code I a b m)).image (decode h J H) := by
    intro S hS
    obtain ⟨L,R,hf,hj,hh,hl,hr,hm⟩ := hc S hS
    obtain ⟨c,ec⟩ := encode hf hj hh hl hr hm
    exact mem_image.mpr ⟨c,mem_univ _,ec⟩
  apply (card_le_card hs).trans
  apply card_image_le.trans
  simp only [Code,card_univ,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,
    Fintype.card_option,pow_add,mul_assoc,le_refl]

end TTOrder.Count
