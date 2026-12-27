module

public import TTOrder.Cost.Prepare.Blocks

/-! Compile the rank-only part of the width-four row selection. If
there are at least 177 removable blocks, the result records the
actual short witness, the family, and the size of the required pivot. -/

@[expose] public section
namespace TTOrder.Prepare
open High Search Finset

structure Pending (I : Type) where
  left : Finset I
  right : Finset I
  pieces : Finset (Finset I)
  size : ℕ

variable {I K : Type} [Fintype I] [DecidableEq I] [Field K]
  {n : I → ℕ} {J H S : Finset I} {w : List I}
  {k : ℕ} {T : Tensor K n}

def Pending.outer (p : Pending I) (S : Finset I) := S \ p.pieces.biUnion id

structure Ready (T : Tensor K n) (J H S : Finset I) (k : ℕ) (p : Pending I) : Prop where
  witness : Product.Witness T p.left p.right S
  left : J ⊆ p.left
  right : H ⊆ p.right
  left_size : p.left.card ≤ J.card + k
  right_size : p.right.card ≤ H.card + k
  no_single : Window.NoSingle T J S
  pieces : p.pieces = Product.family T p.left p.right S
  large : 177 ≤ p.pieces.card
  size : p.size = cutRank T S

def row (w : List I) (J H S : Finset I) (k : ℕ) : Ask I (Node I ⊕ Pending I) :=
  (gate w J S).bind fun
    | some a => .done (.inl a)
    | none =>
      (grow w S k J H).bind fun p =>
        (blocks w p.1 p.2 S).bind fun F =>
          if F.card < 177 then .done (.inl (branch J S))
          else (ask S Sᶜ).map fun r => .inr ⟨p.1,p.2,F,r⟩

def rowCalls (d k : ℕ) := gateCalls d + (k*roundCalls d + (graphCalls d + 1))

theorem row_tests (w : List I) (J H S : Finset I) (k : ℕ) (r : Answer I) :
    (row w J H S k).tests r ≤ rowCalls w.length k := by
  rw [row,Query.tests_bind]
  apply Nat.add_le_add (gate_tests w J S r)
  cases (gate w J S).run r with
  | some a => exact Nat.zero_le _
  | none =>
    rw [Query.tests_bind]
    apply Nat.add_le_add (grow_tests w S J H k r)
    rw [Query.tests_bind,blocks_tests]
    apply Nat.add_le_add_left
    split
    · exact Nat.zero_le _
    rw [Query.tests_map,ask_tests]

theorem Ready.outer_eq {p : Pending I} (h : Ready T J H S k p) :
    p.outer S = Product.outer T p.left p.right S := by
  rw [Pending.outer,h.pieces]
  rfl

variable [Infinite K]

theorem Ready.pivot_size {p : Pending I} (h : Ready T J H S k p) :
    partialRank T (p.outer S) Sᶜ = p.size ∧ p.size ≤ 4 := by
  rw [h.outer_eq,h.size]
  exact ⟨h.witness.partial_eq,h.witness.good⟩

theorem row_spec (hw : w.toFinset = univ) (hj : J ⊆ S) (hh : Disjoint S H)
    (hk : 4 ≤ partialRank T J H + k) :
    match (row w J H S k).run (oracle T) with
    | .inl a => ∀ m, Rule T m J H S k a
    | .inr p => Ready T J H S k p := by
  rw [row,Query.run_bind]
  cases h : (gate w J S).run (oracle T) with
  | some a => exact fun m => gate_some h m H k
  | none =>
    obtain ⟨_,hg,hn⟩ := gate_none hw h
    rw [Query.run_bind,Query.run_bind,blocks_run T hw]
    obtain ⟨hp,hl,hr,ha,hb⟩ := grow_spec hw hj hh hg (hg.trans hk)
    split_ifs
    next hs => exact fun m => .split ⟨_,_,hp,hl,hr,ha,hb,hs⟩
    next hs =>
      rw [Query.run_map,cut_run,min_eq_left (hg.trans (by decide))]
      exact ⟨hp,hl,hr,ha,hb,hn,rfl,le_of_not_gt hs,rfl⟩

omit [Infinite K] in
theorem row_ops {E : Type} [Field E] [DecidableEq K] (φ : K →+* E)
    (C : Train K n w 1) (l : List K)
    (hn : w.Nodup) (ha : w.toFinset = univ) (hs : 5 < l.toFinset.card)
    {W D : ℕ} (hw : ∀ t ≤ w.length, C.bond t ≤ W) (hd : ∀ i ∈ w, n i ≤ D)
    (J H S : Finset I) (k : ℕ) :
    (play C l (row w J H S k)).2 ≤ rowCalls w.length k * capOps w.length D W l.length 5 :=
  (play_cost C l φ hn ha hs hw hd _).trans (Nat.mul_le_mul_right _ (row_tests _ _ _ _ _ _))

end TTOrder.Prepare
