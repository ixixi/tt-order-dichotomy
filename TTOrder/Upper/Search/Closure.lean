module

public import TTOrder.Upper.Search.Lookup

/-! Only visit children of reached nodes. A vertex newly encountered
at depth k has lost at least k axes. -/

@[expose] public section
namespace TTOrder.Search

open Finset

variable {I : Type} [DecidableEq I] {r : Finset I → ℕ} {J G : Finset I}

def reached (a : Finset I → Node I) (G : Finset I) : ℕ → Finset (Finset I)
  | 0 => {G}
  | t+1 => insert G ((reached a G t).biUnion fun X => (a X).children)

variable {a : Finset I → Node I}

theorem reached_root (a : Finset I → Node I) (G : Finset I) (t : ℕ) :
    G ∈ reached a G t := by cases t <;> simp [reached]

theorem reached_child {S Y : Finset I} {t : ℕ} (hs : S ∈ reached a G t)
    (hy : Y ∈ (a S).children) : Y ∈ reached a G (t+1) := by
  rw [reached]
  exact mem_insert_of_mem (mem_biUnion.mpr ⟨S,hs,hy⟩)

theorem reached_mono (a : Finset I → Node I) (G : Finset I) : Monotone (reached a G) := by
  refine monotone_nat_of_le_succ ?_
  intro t
  induction t with
  | zero =>
    rw [reached]
    exact singleton_subset_iff.mpr (reached_root a G 1)
  | succ t ih =>
    intro X hx
    rw [reached] at hx
    rcases mem_insert.mp hx with rfl|hx
    · exact reached_root ..
    obtain ⟨S,hS,hX⟩ := mem_biUnion.mp hx
    exact reached_child (ih hS) hX

variable [Fintype I]

structure Schedule (r : Finset I → ℕ) (J G : Finset I) (a : Finset I → Node I) : Prop where
  start : J ⊆ G
  rule : ∀ S, J ⊆ S → S ⊆ G → Valid r J S (a S)

namespace Schedule

variable (h : Schedule r J G a)
include h

theorem inside {S : Finset I} {t : ℕ} (hs : S ∈ reached a G t) : J ⊆ S ∧ S ⊆ G := by
  induction t generalizing S with
  | zero =>
    rw [reached,mem_singleton] at hs
    subst S
    exact ⟨h.start,Subset.refl _⟩
  | succ t ih =>
    rw [reached] at hs
    rcases mem_insert.mp hs with he|hs
    · subst S
      exact ⟨h.start,Subset.refl _⟩
    obtain ⟨X,hX,hm⟩ := mem_biUnion.mp hs
    obtain ⟨h₁,h₂⟩ := ih hX
    obtain ⟨hj,hy⟩ := (h.rule _ h₁ h₂).smaller _ hm
    exact ⟨hj,hy.1.trans h₂⟩

theorem valid {S : Finset I} {t : ℕ} (hs : S ∈ reached a G t) : Valid r J S (a S) :=
  h.rule _ (h.inside hs).1 (h.inside hs).2

theorem new_size {S : Finset I} {t : ℕ} (hs : S ∈ reached a G (t+1))
    (hn : S ∉ reached a G t) : S.card + (t+1) ≤ G.card := by
  induction t generalizing S with
  | zero =>
    rw [reached] at hs
    rcases mem_insert.mp hs with he|hs
    · exact (hn (he.symm ▸ reached_root ..)).elim
    obtain ⟨X,hX,hm⟩ := mem_biUnion.mp hs
    rw [reached,mem_singleton] at hX
    subst X
    exact card_lt_card (((h.rule G h.start (Subset.refl _)).smaller _ hm).2)
  | succ t ih =>
    rw [reached] at hs
    rcases mem_insert.mp hs with he|hs
    · subst S
      exact (hn (reached_root ..)).elim
    obtain ⟨X,hX,hm⟩ := mem_biUnion.mp hs
    have hx := ih hX fun ht => hn (reached_child ht hm)
    have hlt := card_lt_card (((h.valid hX).smaller _ hm).2)
    omega

theorem closed {S Y : Finset I} (hs : S ∈ reached a G G.card)
    (hy : Y ∈ (a S).children) : Y ∈ reached a G G.card := by
  by_contra hn
  have hlt := h.new_size (reached_child hs hy) hn
  omega

end Schedule
end TTOrder.Search
