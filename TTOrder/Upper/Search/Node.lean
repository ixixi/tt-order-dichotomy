module

public import TTOrder.Upper.Search.Last
public import TTOrder.Upper.Count.Intervals

/-! Specify the local meaning of a node independently of the order
in which its children are evaluated. A single successful child must
be usable with any witness returned by the table. -/

@[expose] public section
namespace TTOrder.Search

open Finset Product

structure Node (I : Type) where
  children : Finset (Finset I)
  lift : List I → Finset (List I)

variable {I : Type} [DecidableEq I] {r : Finset I → ℕ}
  {J S H : Finset I} {i : I}

def stop (I : Type) : Node I := ⟨∅,fun _ => ∅⟩

def step (Y : Finset I) (f : List I → Finset (List I)) : Node I := ⟨{Y},f⟩

def branch (J S : Finset I) : Node I :=
  ⟨(S \ J).image S.erase,fun w => (S \ J).image (fun i => w ++ [i])⟩

variable [Fintype I]

structure Valid (r : Finset I → ℕ) (J S : Finset I) (a : Node I) : Prop where
  smaller : ∀ Y ∈ a.children, J ⊆ Y ∧ Y ⊂ S
  few : a.children.card ≤ Fintype.card I
  liftSize : ∀ Y ∈ a.children, ∀ w, Walk r 4 J Y w →
    (a.lift w).card ≤ 72 * (Fintype.card I + 1) ∧
    ∀ u ∈ a.lift w, u.length ≤ 3 * Fintype.card I
  descend : S ≠ J → Reach r 4 J S → ∃ Y ∈ a.children, Reach r 4 J Y
  ascend : ∀ Y ∈ a.children, ∀ w, Walk r 4 J Y w → ∃ u ∈ a.lift w, Walk r 4 J S u

theorem stop_valid (h : S = J ∨ ¬ Reach r 4 J S) : Valid r J S (stop I) := by
  refine ⟨by simp [stop],by simp [stop],by simp [stop],?_,by simp [stop]⟩
  exact fun hn hs => ((h.resolve_left hn) hs).elim

theorem step_valid {Y : Finset I} (f : List I → Finset (List I))
    (hj : J ⊆ Y) (hy : Y ⊂ S)
    (h : Reach r 4 J S → Reach r 4 J Y)
    (hf : ∀ w, Walk r 4 J Y w → (f w).card ≤ 72 * (w.length + 1) ∧
      (∀ u ∈ f w, u.length ≤ 3 * Fintype.card I) ∧ ∃ u ∈ f w, Walk r 4 J S u) :
    Valid r J S (step Y f) := by
  have he : 0 < Fintype.card I := lt_of_lt_of_le
    (lt_of_le_of_lt (Nat.zero_le _) (card_lt_card hy)) (card_le_univ S)
  refine ⟨?_,?_,?_,fun _ hs => ⟨Y,mem_singleton_self _,h hs⟩,?_⟩
  · simpa [step] using And.intro hj hy
  · simpa [step] using (show 1 ≤ Fintype.card I from he)
  · intro Z hz w hw
    have e : Z = Y := mem_singleton.mp hz
    subst Z
    obtain ⟨ha,hb,_⟩ := hf w hw
    exact ⟨ha.trans (Nat.mul_le_mul_left _ (Nat.succ_le_succ hw.length_bound)),hb⟩
  · intro Z hz w hw
    have e : Z = Y := mem_singleton.mp hz
    subst Z
    exact (hf w hw).2.2

theorem branch_valid (hj : J ⊆ S) (hg : r S ≤ 4) : Valid r J S (branch J S) := by
  refine ⟨?_,card_image_le.trans (card_le_univ _),?_,?_,?_⟩
  · intro Y hy
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hy
    obtain ⟨hs,hn⟩ := mem_sdiff.mp hi
    exact ⟨subset_erase.mpr ⟨hj,hn⟩,erase_ssubset hs⟩
  · intro Y hy w hw
    have h := hw.length_bound
    have h' := (card_lt_card (show Y ⊂ S by
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hy
      exact erase_ssubset (mem_sdiff.mp hi).1)).trans_le (card_le_univ S)
    refine ⟨(card_image_le.trans (card_le_univ (S \ J))).trans (by omega),?_⟩
    intro u hu
    obtain ⟨i,_,rfl⟩ := mem_image.mp hu
    rw [List.length_append,List.length_singleton]
    omega
  · intro hn hs
    obtain ⟨i,hi,he⟩ := last_move hs hn
    exact ⟨_,mem_image.mpr ⟨i,hi,rfl⟩,he⟩
  · intro Y hy w hw
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hy
    exact ⟨_,mem_image.mpr ⟨i,hi,rfl⟩,append_last hg hi hw⟩

end TTOrder.Search
