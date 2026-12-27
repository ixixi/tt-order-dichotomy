module

public import TTOrder.Clock.Input.Guards

/-! In the supplied order all items are read at the first clock slot.
A zero item edge and the initial zero clock edge give six states. -/

@[expose] public section
namespace TTOrder.Input

open Encode

variable {I : Instance} {S : Finset (Axis I)} {i : Item I} {k : ℕ}

theorem rank_eq_width (K : Type) [Field K] (h : Valid3P I) (hs : Separated S) :
    cutRank (gadget K I) S = width S :=
  (rank_separated K h S hs).trans (Separated.card_state S).symm

theorem width_pos (S : Finset (Axis I)) : 0 < width S :=
  Fintype.card_pos_iff.mpr ⟨⟨0, fun _ => 0⟩⟩

theorem width_of_good (h : Valid3P I) (hs : Separated S) (hg : Good S) : width S ≤ 6 :=
  (rank_eq_width ℚ h hs).symm.trans_le ((hg ℚ).trans (by decide))

theorem closed_bound (h : Valid3P I) (D : Finset (Item I)) {p : ℕ} (hp : p < clockSteps I) :
    width (node p (closed D)) ≤ 6 :=
  width_of_good h (separated hp _) (good_closed h _ hp)

/-- Color zero in an item always occurs on an actual edge. -/
theorem zero_range (a k : ℕ) (he : itemColor a k = 0) : 1 ≤ k ∧ k ≤ 4 * a + 17 := by
  unfold itemColor at he
  split_ifs at he <;> first | contradiction | omega

theorem collision (h : Valid3P I) (D : Finset (Item I)) (he : itemColor (I.a i) k = 0) :
    width (node 0 (opened D i k)) = 6 := by
  classical
  let A := node 0 (opened D i k)
  obtain ⟨hk, hk'⟩ := zero_range _ _ he
  have hm := clockSteps_ge h
  let x : Crossing A 0 := ⟨⟨⟨none, ⟨0, by simp only [steps]; omega⟩⟩,
    by change (0 : Color) ∈ clockSlot I.B 0; simp [clockSlot_zero]⟩, (crossing _).mpr rfl⟩
  let y : Crossing A 0 := ⟨⟨⟨some i, ⟨k-1, by simp only [steps]; omega⟩⟩, by
    change (0 : Color) ∈ ({itemColor (I.a i) (k-1+1)} : Finset Color)
    rw [Nat.sub_add_cancel hk, he]
    simp⟩, (crossing _).mpr (by simp [count, opened, Nat.sub_add_cancel hk])⟩
  have different : x ≠ y := by
    intro eq
    have ht := congrArg (fun z : Crossing A 0 => z.val.val.1) eq
    simp [x, y] at ht
  have only {c : Color} (z : Crossing A c) :
      c = 0 ∧ (z.val.val = x.val.val ∨ z.val.val = y.val.val) := by
    rcases z with ⟨⟨⟨_ | j, p⟩, hc⟩, hz⟩
    · have hp : p.val + 1 = 0 + 1 := (crossing _).mp hz
      change c ∈ clockSlot I.B p.val at hc
      rw [Nat.succ.inj hp, clockSlot_zero, Finset.mem_singleton] at hc
      have hp' : p = (⟨0, by simp only [steps]; omega⟩ : Fin (steps I none)) := Fin.ext (Nat.succ.inj hp)
      exact ⟨hc, .inl (congrArg (fun r => (⟨none, r⟩ : Step I)) hp')⟩
    · have hp : p.val + 1 = opened D i k j := (crossing _).mp hz
      by_cases hj : j = i
      · subst j
        simp only [opened, ite_true] at hp
        change c ∈ ({itemColor (I.a i) (p.val + 1)} : Finset Color) at hc
        rw [hp, he, Finset.mem_singleton] at hc
        have hp' : p = (⟨k - 1, by simp only [steps]; omega⟩ : Fin (steps I (some i))) :=
          Fin.ext (by simp; omega)
        exact ⟨hc, .inr (congrArg (fun r => (⟨some i, r⟩ : Step I)) hp')⟩
      · rw [opened, ite_eq_right hj] at hp
        exact (closed_no_cross D j p hp).elim
  have two : crossCount A 0 = 2 := by
    have hp : (Finset.univ : Finset (Crossing A 0)) = {x, y} := by
      ext z
      simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
      exact (only z).2.imp (fun hz => Subtype.ext (Subtype.ext hz))
        (fun hz => Subtype.ext (Subtype.ext hz))
    rw [crossCount, ← Finset.card_univ, hp, Finset.card_pair different]
  have zero (c : Color) (hc : c ≠ 0) : crossCount A c = 0 :=
    Fintype.card_eq_zero_iff.mpr ⟨fun z => hc (only z).1⟩
  change width A = 6
  rw [width, Separated.card_state, two, zero 1 (by decide), zero neutral (by decide)]
  rfl

theorem item_bound (h : Valid3P I) (D : Finset (Item I)) (i : Item I) (k : ℕ) :
    width (node 0 (opened D i k)) ≤ 6 := by
  have hp : 0 < clockSteps I := by have := clockSteps_ge h; omega
  by_cases he : itemColor (I.a i) k = 0
  · exact (collision h D he).le
  · exact width_of_good h (separated hp _) (good_opened h D hp (clockSlot_zero I.B) he)

end TTOrder.Input
