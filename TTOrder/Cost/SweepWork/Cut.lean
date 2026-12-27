module

public import TTOrder.Cost.SweepWork.Cost
public import TTOrder.Cost.Auxiliary.Sweep

/-! Complete cuts use only physical coordinates. The field can have
any size. Visiting only the requested path also gives a concrete
evaluator of the adaptive query tree. -/

@[expose] public section
namespace TTOrder.SweepWork
open Oracle Encoding Height Finset

variable {I K : Type} [DecidableEq I] [Fintype I] [Field K] [DecidableEq K]
  {n : I → ℕ} {w : List I} {D W : ℕ}
  (C : Train K n w 1) (L : Finset I)

theorem cut_decision (hn : w.Nodup) (hall : w.toFinset = univ) (j : ℕ) :
    (test L Lᶜ [] j C).1.isSome = true ↔ j ≤ cutRank C.eval L := by
  rw [Option.isSome_iff_ne_none,← Cut.accepts_iff C hn hall]
  apply not_iff_not.mp
  simp only [test,List.find?_eq_none,decide_eq_true_eq,terminal_eval,not_not,
    Cut.accepts,not_exists,not_and]
  exact vanish L Lᶜ [] C (readout K j)

theorem cut_cost (hw : ∀ t ≤ w.length, C.bond t ≤ W) (hd : ∀ i ∈ w, n i ≤ D) (j : ℕ) :
    (test L Lᶜ [] j C).2 ≤ totalOps j w.length D W 1 := by
  have h := run_size L Lᶜ [] j C
  rw [maxRank,one_pow,mul_one] at h
  apply Nat.add_le_add _ (Nat.mul_le_mul_right _ h)
  apply run_cost_of L Lᶜ [] C _ hw hd
  intro i hi
  have hle : n i ≤ D*1 + 1 := by rw [mul_one]; exact (hd i hi).trans (Nat.le_succ _)
  unfold probes
  split
  · rw [List.length_map,enum_size]
    simpa using Nat.pow_le_pow_left hle j
  next hl =>
    rw [ite_eq_left (mem_compl.mpr hl),List.length_map,enum_size]
    simpa using Nat.pow_le_pow_left hle j

def capped : ℕ → ℕ × ℕ
  | 0 => (0,0)
  | j+1 =>
    let a := test L Lᶜ [] (j+1) C
    if a.1.isSome then (j+1,a.2)
    else let b := capped j; (b.1,a.2+b.2)

def capOps (d D W : ℕ) : ℕ → ℕ
  | 0 => 0
  | j+1 => totalOps (j+1) d D W 1 + capOps d D W j

theorem capped_eq (hn : w.Nodup) (hall : w.toFinset = univ) (j : ℕ) :
    (capped C L j).1 = min (cutRank C.eval L) j := by
  induction j with
  | zero => simp [capped]
  | succ j ih =>
    rw [capped]
    dsimp only
    split
    next h => exact (min_eq_right ((cut_decision C L hn hall _).mp h)).symm
    next h =>
      rw [cut_decision C L hn hall] at h
      dsimp only
      omega

theorem capped_cost (hw : ∀ t ≤ w.length, C.bond t ≤ W) (hd : ∀ i ∈ w, n i ≤ D) (j : ℕ) :
    (capped C L j).2 ≤ capOps w.length D W j := by
  induction j with
  | zero => exact le_rfl
  | succ j ih =>
    rw [capped,capOps]
    dsimp only
    split
    · exact (cut_cost C L hw hd _).trans (Nat.le_add_right _ _)
    exact Nat.add_le_add (cut_cost C L hw hd _) ih

variable {V : Type}

def play : High.Query I V → V × ℕ
  | .done v => (v,0)
  | .ask S f =>
    let a := capped C S 5
    let b := play (f a.1)
    (b.1,a.2+b.2)

theorem play_eq (hn : w.Nodup) (ha : w.toFinset = univ) (q : High.Query I V) :
    (play C q).1 = q.run (cutRank C.eval) := by
  induction q with
  | done => rfl
  | ask S f ih => simp only [play,High.Query.run,capped_eq C _ hn ha,ih]

theorem play_cost (hn : w.Nodup) (ha : w.toFinset = univ)
    (hw : ∀ t ≤ w.length, C.bond t ≤ W) (hd : ∀ i ∈ w, n i ≤ D)
    (q : High.Query I V) :
    (play C q).2 ≤ q.tests (cutRank C.eval) * capOps w.length D W 5 := by
  induction q with
  | done => simp [play,High.Query.tests]
  | ask S f ih =>
    simp only [play,High.Query.tests,capped_eq C _ hn ha]
    rw [Nat.succ_mul,add_comm]
    exact Nat.add_le_add (ih _) (capped_cost C S hw hd 5)

end TTOrder.SweepWork
