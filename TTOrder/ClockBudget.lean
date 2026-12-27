module

public import Mathlib.Data.Nat.Basic

/-! This is the arithmetic after a separated-cut rank identity has been proved.
The identity itself is a separate obligation. -/

@[expose] public section
namespace TTOrder

/-- Rank contribution of the three matching sectors. -/
def sectorCost (x y z : ℕ) : ℕ := 2 ^ x + 2 ^ y + 2 ^ z

private theorem two_pow_pos (a : ℕ) : 1 ≤ 2 ^ a := by
  induction a with
  | zero => simp
  | succ a ih => rw [Nat.pow_succ]; omega

private theorem budget_one (a b c : ℕ) (h : sectorCost a b c ≤ 5) : a ≤ 1 := by
  unfold sectorCost at h
  have hb := two_pow_pos b
  have hc := two_pow_pos c
  match a with
  | 0 => omega
  | 1 => omega
  | n + 2 =>
    have hn := two_pow_pos n
    rw [Nat.pow_succ, Nat.pow_succ] at h
    omega

/-- At most two crossing edges, in distinct sectors. -/
theorem sectorCost_le_five (a b c : ℕ) :
    sectorCost a b c ≤ 5 ↔ a ≤ 1 ∧ b ≤ 1 ∧ c ≤ 1 ∧ a + b + c ≤ 2 := by
  constructor
  · intro h
    have ha := budget_one a b c h
    have hb : b ≤ 1 := budget_one b a c (by unfold sectorCost at h ⊢; omega)
    have hc : c ≤ 1 := budget_one c a b (by unfold sectorCost at h ⊢; omega)
    refine ⟨ha, hb, hc, ?_⟩
    by_cases he : a + b + c ≤ 2
    · exact he
    have ea : a = 1 := by omega
    have eb : b = 1 := by omega
    have ec : c = 1 := by omega
    subst a; subst b; subst c
    simp [sectorCost] at h
  · rintro ⟨ha, hb, hc, ht⟩
    have aux (x : ℕ) (hx : x ≤ 1) : 2 ^ x = x + 1 := by
      rcases (show x = 0 ∨ x = 1 by omega) with rfl | rfl <;> decide
    unfold sectorCost
    rw [aux a ha, aux b hb, aux c hc]
    omega

end TTOrder
