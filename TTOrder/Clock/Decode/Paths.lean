module

public import TTOrder.Clock.Decode.Count

/-! A single change of side determines the read count up to reversal.
The clock is oriented, and the item word is invariant under reversal. -/

@[expose] public section
namespace TTOrder.Decode

variable {I : Instance} {S : Finset (Axis I)} {t : Track I} {i : Item I} {k : ℕ}

def side (S : Finset (Axis I)) (t : Track I) (p : ℕ) : Bool :=
  if h : p ≤ steps I t then vertexSide S (vertexAt I t p h) else false

def Change (S : Finset (Axis I)) (t : Track I) (k : ℕ) : Prop :=
  k < steps I t ∧ side S t k ≠ side S t (k + 1)

theorem item_side (S : Finset (Axis I)) (i : Item I) (p : Fin (4 * I.a i + 18)) :
    Sum.inl (item i p) ∈ S ↔ side S (some i) p.val = true := by
  have hp : p.val ≤ steps I (some i) := by simp only [steps]; omega
  simp [side, hp, vertexAt, vertexSide, item, axisSide]

theorem clock_side (S : Finset (Axis I)) (p : Fin (clockSteps I - 1)) :
    Sum.inl (clock I p) ∈ S ↔ side S none (p.val + 1) = true := by
  have hp : p.val + 1 ≤ steps I none := by simp only [steps]; omega
  have hn : p.val + 1 ≠ clockSteps I := by omega
  simp [side, hp, vertexAt, hn, vertexSide, clock, axisSide]

theorem start_side (ho : Oriented S false) : side S none 0 = true := by
  simp [side, vertexAt, vertexSide, axisSide, (ho 0).1]

theorem stop_side (h : Valid3P I) (ho : Oriented S false) :
    side S none (steps I none) = false := by
  have hn : clockSteps I ≠ 0 := by have := clockSteps_ge h; omega
  have hs : Sum.inr (true, 0) ∉ S := (ho 0).2
  simp [side, steps, vertexAt, hn, vertexSide, axisSide, hs]

theorem constant_between {a b : ℕ} (hab : a ≤ b) (hb : b ≤ steps I t)
    (hc : ∀ p, a ≤ p → p < b → ¬Change S t p) :
    side S t a = side S t b := by
  induction b, hab using Nat.le_induction with
  | base => rfl
  | succ b hab ih =>
    have he := ih (by omega) (fun p hlo hhi => hc p hlo (by omega))
    exact he.trans (by_contra fun hn => hc b hab (by omega) ⟨hb, hn⟩)

theorem clock_change (h : Valid3P I) (ho : Oriented S false) :
    ∃ p, Change S none p := by
  by_contra hn
  have he := constant_between (a := 0) (t := none) (Nat.zero_le _) (le_refl _)
    (fun p _ _ he => hn ⟨p, he⟩)
  rw [start_side ho, stop_side h ho] at he
  contradiction

theorem Active.change (ha : Active S i) : ∃ p, Change S (some i) p := by
  by_contra hn
  have he (p : Fin (4 * I.a i + 18)) :
      side S (some i) 0 = side S (some i) p.val :=
    constant_between (Nat.zero_le _) (by simp only [steps]; omega) (fun q _ _ hq => hn ⟨q, hq⟩)
  unfold Active count at ha
  cases hs : side S (some i) 0 <;>
    simp [item_side, ← he, hs] at ha
  omega

theorem Change.profile (hc : Change S t k) (hu : ∀ p, Change S t p → p = k)
    {p : ℕ} (hp : p ≤ steps I t) : side S t p = side S t 0 ↔ p ≤ k := by
  have hk := hc.1
  have hlo (j : ℕ) (hj : j ≤ k) : side S t 0 = side S t j :=
    constant_between (Nat.zero_le _) (by omega) (fun q _ hq he => by have := hu q he; omega)
  by_cases h : p ≤ k
  · exact iff_of_true (hlo _ h).symm h
  have he : side S t (k + 1) = side S t p :=
    constant_between (by omega) hp (fun q hq _ he => by have := hu q he; omega)
  exact iff_of_false (fun hh => hc.2 ((hlo k le_rfl).symm.trans (he.trans hh).symm)) h

theorem Change.clock_position (hc : Change S none k) (ho : Oriented S false)
    (hu : ∀ p, Change S none p → p = k) : count S (clock I) = k := by
  have hk : k < clockSteps I := hc.1
  apply count_prefix (by omega)
  intro p
  rw [clock_side, ← start_side ho, hc.profile hu (by simp only [steps]; omega)]
  omega

theorem Change.item_color (hc : Change S (some i) k)
    (hu : ∀ p, Change S (some i) p → p = k) :
    itemColor (I.a i) (k + 1) = itemColor (I.a i) (count S (item i)) := by
  have hk : k < 4 * I.a i + 17 := hc.1
  have he (p : Fin (4 * I.a i + 18)) :
      side S (some i) p.val = side S (some i) 0 ↔ p.val ≤ k :=
    hc.profile hu (by simp only [steps]; omega)
  cases hs : side S (some i) 0 with
  | true =>
    have hn : count S (item i) = k + 1 := by
      apply count_prefix (by omega)
      intro p
      rw [item_side, ← hs, he]
      omega
    rw [hn]
  | false =>
    have hn : count Sᶜ (item i) = k + 1 := by
      apply count_prefix (by omega)
      intro p
      rw [Finset.mem_compl, item_side, Bool.not_eq_true, ← hs, he]
      omega
    have := count_compl S (item i)
    rw [show count S (item i) = 4 * I.a i + 18 - (k + 1) by omega,
      itemColor_reverse _ _ (by omega) (by omega)]

end TTOrder.Decode
