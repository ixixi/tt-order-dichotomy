module

public import TTOrder.Cost.Program.Table
public import TTOrder.Cost.Encoding.Answer

/-! Query counts across the installed intervals and the root of every
component. These charges evaluate a family of rules once it is supplied. -/

@[expose] public section
namespace TTOrder.Program
open Finset Search High
variable {I K : Type} [Fintype I] [DecidableEq I] [Field K]
  {n : I → ℕ} {T : Tensor K n} {m : Memo I} {a : Finset I → Node I}

noncomputable def calls (T : Tensor K n) (m : Memo I) (a : Finset I → Node I) :=
  (evaluate ∅ univ a).tests (cutRank T) +
    ∑ B ∈ keys T, (evaluate (m B).left (m B).rightᶜ (m B).plan).tests (cutRank T)

theorem perRow_mono {x y : ℕ} (h : x ≤ y) : perRow x ≤ perRow y :=
  Nat.mul_le_mul (Nat.succ_le_succ
    (Nat.mul_le_mul h (Nat.mul_le_mul_left _ (Nat.succ_le_succ h))))
    (Nat.succ_le_succ (Nat.mul_le_mul_left _ h))

theorem calls_bound [Infinite K] (h : Built T m a) (ht : T ≠ 0)
    (hs : ∀ i j, SameComponent T i j) :
    calls T m a ≤ rows T m a * perRow (Fintype.card I) := by
  rw [calls,rows,add_mul]
  apply Nat.add_le_add
  · rw [evaluate,Query.tests_map]
    exact stages_cost ((h.sound ht hs).1.1) _
  · rw [Finset.sum_mul]
    apply sum_le_sum
    intro B hb
    rw [entries,evaluate,Query.tests_map]
    exact stages_cost (h.saved ht hs _ hb).2.1 _

theorem all_calls [Infinite K] {N : ℕ} (hd : Fintype.card I ≤ N)
    {x : Coord n} (hx : T x ≠ 0) (a : Forest I) (m : (C : Finset I) → Memo ↥C)
    (hb : ∀ C ∈ components T, Built (factorOn T x C) (m C) (a C))
    (hr : ∑ C ∈ components T, rows (factorOn T x C) (m C) (a C) ≤ rowBound N) :
    ∑ C ∈ components T, calls (factorOn T x C) (m C) (a C) ≤ rowBound N * perRow N := by
  refine le_trans ?_ (Nat.mul_le_mul_right (perRow N) hr)
  rw [Finset.sum_mul]
  refine sum_le_sum fun C hc =>
    (calls_bound (hb C hc) (factorOn_ne_zero hx C) (factorOn_single hx hc)).trans ?_
  apply Nat.mul_le_mul_left
  apply perRow_mono
  rw [Fintype.card_coe]
  exact (card_le_univ C).trans hd

variable {V : Type}

def relay (C : Finset I) : Query ↥C V → Query I V
  | .done v => .done v
  | .ask S f => .ask (S.image Subtype.val) fun k => relay C (f k)

omit [Fintype I] in
theorem relay_eq {C : Finset I} (q : Query ↥C V)
    {r : Finset I → ℕ} {s : Finset ↥C → ℕ}
    (h : ∀ X, s X = r (X.image Subtype.val)) :
    (relay C q).run r = q.run s ∧ (relay C q).tests r = q.tests s := by
  induction q with
  | done => exact ⟨rfl,rfl⟩
  | ask S f ih => simp only [relay,Query.run,Query.tests,h,(ih _).1,(ih _).2,and_self]

theorem component_eq [Infinite K] {C : Finset I} {x : Coord n}
    (hx : T x ≠ 0) (hc : C ∈ components T)
    (q : Query ↥C V) :
    (relay C q).run (cutRank T) = q.run (cutRank (factorOn T x C)) ∧
    (relay C q).tests (cutRank T) = q.tests (cutRank (factorOn T x C)) :=
  relay_eq q (factorOn_rank hx (component_rank (ne_zero_of_entry hx) hc).le)

end TTOrder.Program
