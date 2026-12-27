module

public import TTOrder.Upper.Repair.Move

/-! At a gap all but one of the chosen blocks are whole.
First finish the candidate, then vary the star. -/

@[expose] public section
namespace TTOrder.Repair

open Finset

variable {I : Type} [DecidableEq I] {D U V : Finset (Finset I)}
  {B Z Q P : Finset I} {w : List I} {r g : Finset I → ℕ}

structure Gap (D U V : Finset (Finset I)) (B Q : Finset I) : Prop where
  pairwise : ∀ X ∈ D, ∀ Y ∈ D, X ≠ Y → Disjoint X Y
  left : U ⊆ D
  right : V ⊆ D
  before : ∀ X ∈ U, X ⊆ Q
  after : ∀ X ∈ V, Disjoint X Q
  active : B ∈ D
  free : B ∉ U ∪ V
  whole : ∀ X ∈ D, X ≠ B → X ⊆ Q ∨ Disjoint X Q

namespace Gap
variable (a : Gap D U V B Q)
include a

theorem left_away (X) (hx : X ∈ U) : Disjoint X B :=
  a.pairwise X (a.left hx) B a.active (by rintro rfl; exact a.free (mem_union_left _ hx))

theorem right_away (X) (hx : X ∈ V) : Disjoint X B :=
  a.pairwise X (a.right hx) B a.active (by rintro rfl; exact a.free (mem_union_right _ hx))

theorem move (hl : Q \ B ⊆ P) (hr : P ⊆ Q ∪ B) :
    Gap D U V B P ∧ P \ D.biUnion id = Q \ D.biUnion id := by
  have carry {X : Finset I} (hd : Disjoint X B) (he : X ⊆ Q) : X ⊆ P :=
    (subset_sdiff.mpr ⟨he,hd⟩).trans hl
  have away {X : Finset I} (hd : Disjoint X B) (he : Disjoint X Q) : Disjoint X P :=
    (disjoint_union_right.mpr ⟨he,hd⟩).mono_right hr
  refine ⟨⟨a.pairwise,a.left,a.right,fun X hx => carry (a.left_away X hx) (a.before X hx),
    fun X hx => away (a.right_away X hx) (a.after X hx),a.active,a.free,?_⟩,?_⟩
  · intro X hx hne
    have h := a.pairwise X hx B a.active hne
    exact (a.whole X hx hne).imp (carry h) (away h)
  · ext i
    have h₀ : i ∈ B → i ∈ D.biUnion id :=
      fun hi => mem_biUnion.mpr ⟨B,a.active,hi⟩
    have h₁ : i ∈ Q ∧ i ∉ B → i ∈ P := fun h => hl (mem_sdiff.mpr h)
    have h₂ : i ∈ P → i ∈ Q ∨ i ∈ B := fun h => mem_union.mp (hr h)
    simp only [mem_sdiff]
    tauto

theorem next (hz : Z ∈ D) (hf : Z ∉ U ∪ V) :
    Gap D U V Z (Q ∪ B) ∧ (Q ∪ B) \ D.biUnion id = Q \ D.biUnion id := by
  obtain ⟨a',he⟩ := a.move (sdiff_subset.trans subset_union_left) (Subset.refl (Q ∪ B))
  refine ⟨⟨a.pairwise,a.left,a.right,a'.before,a'.after,hz,hf,?_⟩,he⟩
  intro X hx _
  by_cases hb : X = B
  · exact .inl (hb ▸ subset_union_right)
  · exact a'.whole X hx hb

theorem insert_path (h : Walk g 4 ∅ B w)
    (he : ∀ P, Gap D U V B P → P \ D.biUnion id = Q \ D.biUnion id → r P = g (B ∩ P)) :
    Walk r 4 (Q \ B) (Q ∪ B) w := by
  refine ⟨sdiff_subset.trans subset_union_left,h.2.1,?_,?_⟩
  · rw [h.2.2.1]
    ext i
    simp only [mem_sdiff,mem_union,notMem_empty]
    tauto
  · intro t ht
    let X := cutAt ∅ w t
    have hx : X ⊆ B := (h.inside ht).2
    have hq : (Q \ B) ∪ X ⊆ Q ∪ B :=
      union_subset (sdiff_subset.trans subset_union_left) (hx.trans subset_union_right)
    obtain ⟨a',he'⟩ := a.move subset_union_left hq
    have hi : B ∩ (Q \ B ∪ X) = X := by
      ext i
      have hu : i ∈ X → i ∈ B := fun h => hx h
      simp only [mem_inter,mem_union,mem_sdiff]
      tauto
    have eq : cutAt (Q \ B) w t = (Q \ B) ∪ X := by simp [X,cutAt]
    rw [eq,he _ a' he',hi]
    exact h.2.2.2 t ht

end Gap
end TTOrder.Repair
