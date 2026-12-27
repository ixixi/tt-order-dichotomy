module

public import TTOrder.Upper.Search.Rule
public import TTOrder.Cost.SweepWork

/-! An adaptive query uses a bit to distinguish left and right axes.
Each answer is a partial rank capped at five. Complete cuts are
encoded as complementary pairs. -/

@[expose] public section
namespace TTOrder.Prepare
open High Finset

abbrev Ask (I A : Type) := Query (I × Bool) A
abbrev Answer (I : Type) := Finset (I × Bool) → ℕ

variable {I K F A : Type} [DecidableEq I] [Field K] [Field F]
  {n : I → ℕ} {w : List I} {D W : ℕ}

def code (L R : Finset I) : Finset (I × Bool) :=
  (L.image fun i => (i,false)) ∪ (R.image fun i => (i,true))

def ask (L R : Finset I) : Ask I ℕ := .ask (code L R) Query.done

theorem ask_tests (r : Answer I) (L R : Finset I) : (ask L R).tests r = 1 := rfl

variable [Fintype I]

def side (U : Finset (I × Bool)) (b : Bool) := univ.filter fun i => (i,b) ∈ U

theorem side_code (L R : Finset I) :
    side (code L R) false = L ∧ side (code L R) true = R := by
  constructor <;> ext <;> simp [code,side]

noncomputable def oracle (T : Tensor K n) : Answer I :=
  fun U => partialRank T (side U false) (side U true)

theorem ask_run (T : Tensor K n) (L R : Finset I) :
    (ask L R).run (oracle T) = min (partialRank T L R) 5 := by
  rw [ask,Query.run,Query.run,oracle,(side_code L R).1,(side_code L R).2]

theorem cut_run (T : Tensor K n) (L : Finset I) :
    (ask L Lᶜ).run (oracle T) = min (cutRank T L) 5 := by
  rw [ask_run,partialRank_compl]

variable [DecidableEq K] (C : Train K n w 1) (l : List K)

def capped (L R : Finset I) : ℕ → ℕ × ℕ
  | 0 => (0,0)
  | j+1 =>
    let a := SweepWork.test L R l (j+1) C
    if a.1.isSome then (j+1,a.2)
    else let b := capped L R j; (b.1,a.2+b.2)

def capOps (d D W g : ℕ) : ℕ → ℕ
  | 0 => 0
  | j+1 => SweepWork.totalOps (j+1) d D W g + capOps d D W g j

theorem capped_eq (φ : K →+* F) (hn : w.Nodup) (ha : w.toFinset = univ)
    {L R : Finset I} (hd : Disjoint L R) {j : ℕ} (hs : j < l.toFinset.card) :
    (capped C l L R j).1 = min (partialRank (fun x => φ (C.eval x)) L R) j := by
  induction j with
  | zero => simp [capped]
  | succ j ih =>
    have he := SweepWork.decision L R l φ C hn ha hd hs
    rw [capped]
    dsimp only
    split
    next h => exact (min_eq_right (he.mpr (Option.isSome_iff_ne_none.mp h))).symm
    next h =>
      rw [Option.isSome_iff_ne_none,← he] at h
      have := ih (Nat.lt_trans (Nat.lt_succ_self _) hs)
      dsimp only
      omega

omit [Fintype I] in
theorem capped_cost (hw : ∀ t ≤ w.length, C.bond t ≤ W) (hd : ∀ i ∈ w, n i ≤ D)
    (L R : Finset I) {j : ℕ} (hs : j < l.toFinset.card) :
    (capped C l L R j).2 ≤ capOps w.length D W l.length j := by
  induction j with
  | zero => exact le_rfl
  | succ j ih =>
    have h := SweepWork.test_cost L R l C hs hw hd
    rw [capped,capOps]
    dsimp only
    split
    · exact h.trans (Nat.le_add_right _ _)
    exact Nat.add_le_add h (ih (Nat.lt_trans (Nat.lt_succ_self _) hs))

def answer (U : Finset (I × Bool)) : ℕ × ℕ :=
  let L := side U false
  let R := side U true
  if Disjoint L R then capped C l L R 5 else (0,0)

def play : Ask I A → A × ℕ
  | .done a => (a,0)
  | .ask U f =>
    let a := answer C l U
    let t := play (f a.1)
    (t.1,a.2+t.2)

theorem answer_eq (φ : K →+* F) (hn : w.Nodup) (ha : w.toFinset = univ)
    (hs : 5 < l.toFinset.card) (U : Finset (I × Bool)) :
    (answer C l U).1 = min (oracle (fun x => φ (C.eval x)) U) 5 := by
  unfold answer oracle
  dsimp only
  split
  next h => exact capped_eq C l φ hn ha h hs
  next h => simp [partialRank,h]

theorem play_eq (φ : K →+* F) (hn : w.Nodup) (ha : w.toFinset = univ)
    (hs : 5 < l.toFinset.card) (q : Ask I A) :
    (play C l q).1 = q.run (oracle (fun x => φ (C.eval x))) := by
  induction q with
  | done => rfl
  | ask U f ih => simp only [play,Query.run,answer_eq C l φ hn ha hs,ih]

theorem play_cost (φ : K →+* F) (hn : w.Nodup) (ha : w.toFinset = univ)
    (hs : 5 < l.toFinset.card)
    (hw : ∀ t ≤ w.length, C.bond t ≤ W) (hd : ∀ i ∈ w, n i ≤ D)
    (q : Ask I A) :
    (play C l q).2 ≤ q.tests (oracle (fun x => φ (C.eval x))) * capOps w.length D W l.length 5 := by
  induction q with
  | done => simp [play,Query.tests]
  | ask U f ih =>
    have ht : (answer C l U).2 ≤ capOps w.length D W l.length 5 := by
      unfold answer
      dsimp only
      split
      · exact capped_cost C l hw hd _ _ hs
      exact Nat.zero_le _
    simp only [play,Query.tests,answer_eq C l φ hn ha hs]
    rw [Nat.succ_mul,add_comm]
    exact Nat.add_le_add (ih _) ht

end TTOrder.Prepare
