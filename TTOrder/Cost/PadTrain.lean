module

public import TTOrder.Cost.Labels

/-! Padding an explicit train by disjoint paths. The first physical value
selects an initial state, and the last core sends all paths to the same
right boundary. The construction also applies to a single core. -/

@[expose] public section
namespace TTOrder.Train

variable {I K : Type} {n : I → ℕ} {p q t : ℕ} {i : I} {w : List I}

namespace Pad

/-- Incoming dimension of a suffix after the first core. -/
abbrev width : List I → ℕ → ℕ → ℕ
  | [], _, _ => 1
  | _ :: _, q, t => q + t

/-- Old and fresh states are disjoint until reaching the right boundary. -/
def state : (w : List I) → Fin q ⊕ Fin t → Fin (width w q t)
  | [], _ => (0 : Fin 1)
  | _ :: _, s => finSumFinEquiv s

variable [Field K]

/-- Extend an old row by zeros at internal bonds. -/
def oldRow (t : ℕ) : {w : List I} → {q : ℕ} → Train K n w q →
    (Fin q → K) → Fin (width w q t) → K
  | _, _, .nil, a, _ => a 0
  | _, _, .cons _ _, a, k => Sum.elim a (fun _ => 0) (finSumFinEquiv.symm k)

/-- For an old state use the original row on old slices. A fresh state
passes only its own fresh slice and continues in that state. -/
def row (C : Train K n w q) (G : Fin (n i) → Matrix (Fin p) (Fin q) K)
    (x : Fin (n i + t)) : Fin p ⊕ Fin t → Fin (width w q t) → K
  | .inl r => Sum.elim (fun v => oldRow t C (G v r)) (fun _ => 0) (finSumFinEquiv.symm x)
  | .inr j => fun k =>
      if x = finSumFinEquiv (.inr j) ∧ k = state w (.inr j) then 1 else 0

def suffix (t : ℕ) : {w : List I} → {p : ℕ} → Train K n w p →
    Train K (fun i => n i + t) w (width w p t)
  | _, _, .nil => .nil
  | _, _, .cons G C => .cons
      (fun x => Matrix.of fun r => row C G x (finSumFinEquiv.symm r)) (suffix t C)

def initial {m : ℕ} (x : Fin (m + t)) : Fin 1 ⊕ Fin t :=
  Sum.elim (fun _ => .inl 0) Sum.inr (finSumFinEquiv.symm x)

end Pad

variable [Field K]

/-- Add one path per fresh label without changing the boundary dimensions. -/
def pad (t : ℕ) : {w : List I} → Train K n w 1 → Train K (fun i => n i + t) w 1
  | _, .nil => .nil
  | _, .cons G C => .cons
      (fun x => Matrix.of fun _ => Pad.row C G x (Pad.initial x)) (Pad.suffix t C)

namespace Pad

theorem bond_suffix (C : Train K n w p) (t k : ℕ) :
    (suffix t C).bond k = if k < w.length then C.bond k + t else C.bond k := by
  induction C generalizing k with
  | nil => cases k <;> simp [suffix, bond, width]
  | cons G C ih =>
    cases k with
    | zero => simp [suffix, bond, width]
    | succ k => simpa [suffix, bond] using ih k

theorem sum_oldRow (C : Train K n w q) (a : Fin q → K) (y : Fin (width w q t) → K) :
    ∑ k, oldRow t C a k * y k = ∑ b, a b * y (state w (.inl b)) := by
  cases C with
  | nil =>
    change (∑ k : Fin 1, a 0 * y k) = ∑ b : Fin 1, a b * y (0 : Fin 1)
    simp
  | @cons i w q r G C =>
    refine ((finSumFinEquiv (m := q) (n := t)).sum_comp
      (fun k => oldRow t (.cons G C) a k * y k)).symm.trans ?_
    rw [Fintype.sum_sum_type]
    simp [oldRow, state]

theorem step (C : Train K n w q) (G : Fin (n i) → Matrix (Fin p) (Fin q) K)
    (x : Coord (fun i => n i + t)) (s : Fin p ⊕ Fin t) :
    (suffix t (.cons G C)).run x (state (i :: w) s) 0 =
      ∑ k, row C G (x i) s k * (suffix t C).run x k 0 := by
  rw [suffix, run, state, Matrix.mul_apply]
  simp only [Matrix.of_apply, Equiv.symm_apply_apply]

theorem step_old (C : Train K n w q) (G : Fin (n i) → Matrix (Fin p) (Fin q) K)
    (x : Coord (fun i => n i + t)) (r : Fin p) :
    (suffix t (.cons G C)).run x (state (i :: w) (.inl r)) 0 =
      Sum.elim (fun v => ∑ b, G v r b * (suffix t C).run x (state w (.inl b)) 0)
        (fun _ => 0) (finSumFinEquiv.symm (x i)) := by
  rw [step]
  simp only [row]
  cases finSumFinEquiv.symm (x i) with
  | inl v => exact sum_oldRow C (G v r) (fun k => (suffix t C).run x k 0)
  | inr j => simp

theorem step_fresh (C : Train K n w q) (G : Fin (n i) → Matrix (Fin p) (Fin q) K)
    (x : Coord (fun i => n i + t)) (j : Fin t) :
    (suffix t (.cons G C)).run x (state (i :: w) (.inr j)) 0 =
      if x i = finSumFinEquiv (.inr j) then (suffix t C).run x (state w (.inr j)) 0
      else 0 := by
  rw [step]
  by_cases h : x i = finSumFinEquiv (.inr j) <;>
    simp only [row, h, true_and, false_and, ite_true, ite_false, ite_mul, zero_mul] <;> simp

theorem run_old (C : Train K n w p) (t : ℕ) (y : Coord n) (r : Fin p) :
    (suffix t C).run (padIndex n t (.inl y)) (state w (.inl r)) 0 = C.run y r 0 := by
  induction C with
  | nil =>
    have : r = 0 := Subsingleton.elim _ _
    subst r
    rfl
  | cons G C ih =>
    rw [step_old, run, Matrix.mul_apply]
    simp only [ih]
    simp only [padIndex, Equiv.symm_apply_apply, Sum.elim_inl]

theorem support_old (C : Train K n w p) (x : Coord (fun i => n i + t)) (r : Fin p)
    (h : (suffix t C).run x (state w (.inl r)) 0 ≠ 0) :
    ∀ i ∈ w, ∃ v : Fin (n i), x i = finSumFinEquiv (.inl v) := by
  induction C with
  | nil => simp
  | @cons i w p q G C ih =>
    rw [step_old] at h
    cases hv : finSumFinEquiv.symm (x i) with
    | inr j =>
      rw [hv, Sum.elim_inr] at h
      contradiction
    | inl v =>
      rw [hv, Sum.elim_inl] at h
      obtain ⟨b, _, hb⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
      exact List.forall_mem_cons.mpr
        ⟨⟨v, finSumFinEquiv.symm_apply_eq.mp hv⟩, ih b (mul_ne_zero_iff.mp hb).2⟩

open scoped Classical in
theorem run_fresh (C : Train K n w p) (x : Coord (fun i => n i + t)) (j : Fin t) :
    (suffix t C).run x (state w (.inr j)) 0 =
      if ∀ i ∈ w, x i = finSumFinEquiv (.inr j) then 1 else 0 := by
  induction C with
  | nil => simp [suffix, state, run]
  | cons G C ih =>
    rw [step_fresh, ih]
    simp only [List.forall_mem_cons]
    split_ifs <;> tauto

theorem eval_initial (C : Train K n w q) (G : Fin (n i) → Matrix (Fin 1) (Fin q) K)
    (x : Coord (fun i => n i + t)) :
    ((cons G C).pad t).eval x =
      (suffix t (.cons G C)).run x (state (i :: w) (initial (x i))) 0 := by
  rw [eval, pad, run, Matrix.mul_apply, step]
  rfl

end Pad

/-- Exactly the internal bonds gain the fresh states. -/
theorem bond_pad (C : Train K n w 1) (t k : ℕ) :
    (C.pad t).bond k =
      if 0 < k ∧ k < w.length then C.bond k + t else C.bond k := by
  cases C with
  | nil => cases k <;> simp [pad, bond]
  | cons G C =>
    cases k with
    | zero => simp [pad, bond]
    | succ k => simpa [pad, bond] using Pad.bond_suffix C t k

theorem bond_pad_internal (C : Train K n w 1) (t : ℕ) {k : ℕ}
    (hk : 0 < k) (hw : k < w.length) :
    (C.pad t).bond k = C.bond k + t := by
  rw [bond_pad, ite_eq_left ⟨hk, hw⟩]

theorem bond_pad_boundary (C : Train K n w 1) (t : ℕ) :
    (C.pad t).bond 0 = 1 ∧ (C.pad t).bond w.length = 1 := by
  have last {v : List I} {q : ℕ} (D : Train K n v q) : D.bond v.length = 1 := by
    induction D with
    | nil => rfl
    | cons G D ih => exact ih
  simp [bond_pad, last, bond]

theorem bounded_pad (C : Train K n w 1) {b : ℕ} (h : C.Bounded b) (t : ℕ) :
    (C.pad t).Bounded (b + t) := by
  intro k hk
  have := h k hk
  rw [bond_pad]
  split <;> omega

/-- The local construction realizes semantic padding. The word only needs
to cover the axes, so the evaluation also works with repeated axes. -/
theorem eval_pad [Fintype I] [DecidableEq I] (C : Train K n w 1) (t : ℕ)
    (hw : w ≠ []) (hs : w.toFinset = Finset.univ) :
    (C.pad t).eval = TTOrder.pad C.eval t := by
  classical
  cases C with
  | nil => contradiction
  | @cons i w _ q G C =>
    let : Nonempty I := ⟨i⟩
    have hall (j : I) : j ∈ i :: w :=
      List.mem_toFinset.mp (by rw [hs]; exact Finset.mem_univ j)
    funext x
    rw [Pad.eval_initial]
    by_cases hx : x ∈ Set.range (padIndex n t)
    · obtain ⟨u, rfl⟩ := hx
      rw [pad_apply]
      cases u with
      | inl y =>
        have he : Pad.initial (padIndex n t (.inl y) i) = .inl 0 := by
          simp only [Pad.initial, padIndex, Equiv.symm_apply_apply, Sum.elim_inl]
        rw [he, Pad.run_old]
        rfl
      | inr j =>
        have he : Pad.initial (padIndex n t (.inr j) i) = .inr j := by
          simp only [Pad.initial, padIndex, Equiv.symm_apply_apply, Sum.elim_inr]
        rw [he, Pad.run_fresh, ite_eq_left (by exact fun _ _ => rfl)]
        rfl
    rw [pad_other _ hx]
    cases Pad.initial (x i) with
    | inl r =>
      by_contra hn
      have ho := Pad.support_old (.cons G C) x r hn
      choose y hy using fun j => ho j (hall j)
      exact hx ⟨.inl y, funext fun j => (hy j).symm⟩
    | inr j =>
      rw [Pad.run_fresh]
      exact ite_eq_right (fun h => hx ⟨.inr j, funext fun k => (h k (hall k)).symm⟩)

end TTOrder.Train
