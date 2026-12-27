module

public import TTOrder.Cost.PadTrain

/-! Row determinism for any physical dimensions. A new label adds a
separate path that can never re-enter the original train. -/

@[expose] public section
namespace TTOrder.Train

variable {I K : Type} [Field K] {n : I → ℕ} {i : I} {w : List I} {p q t : ℕ}

def PartialRow (a : Fin q → K) :=
  (∀ j, a j = 0 ∨ a j = 1) ∧ ∀ j k, a j = 1 → a k = 1 → j = k

def Deterministic : {w : List I} → {p : ℕ} → Train K n w p → Prop
  | _,_,.nil => True
  | _,_,.cons G C => (∀ x j, PartialRow (G x j)) ∧ Deterministic C

namespace Pad

theorem partial_old (C : Train K n w q) {a : Fin q → K} (ha : PartialRow a) (t : ℕ) :
    PartialRow (oldRow t C a) := by
  cases C with
  | nil => exact ⟨fun _ => ha.1 0,fun _ _ _ _ => Subsingleton.elim ..⟩
  | @cons i w q r G C =>
    constructor
    · intro j
      simp only [oldRow]
      cases finSumFinEquiv.symm j with
      | inl b => exact ha.1 b
      | inr b => exact .inl rfl
    · intro j k hj hk
      apply finSumFinEquiv.symm.injective
      simp only [oldRow] at hj hk
      cases ej : finSumFinEquiv.symm j with
      | inr b => simp [ej] at hj
      | inl b =>
        cases ek : finSumFinEquiv.symm k with
        | inr c => simp [ek] at hk
        | inl c =>
          simp only [ej,Sum.elim_inl] at hj
          simp only [ek,Sum.elim_inl] at hk
          exact congrArg Sum.inl (ha.2 b c hj hk)

theorem partial_row (C : Train K n w q) {G : Fin (n i) → Matrix (Fin p) (Fin q) K}
    (hg : ∀ x j, PartialRow (G x j)) (x : Fin (n i + t)) (s : Fin p ⊕ Fin t) :
    PartialRow (row C G x s) := by
  cases s with
  | inl r =>
    rw [row]
    cases finSumFinEquiv.symm x with
    | inl v => exact partial_old C (hg v r) _
    | inr v => simp [PartialRow]
  | inr r =>
    constructor
    · intro j
      simp only [row]
      split <;> simp
    · intro j k hj hk
      simp only [row] at hj hk
      split at hj <;> simp_all only [zero_ne_one]
      split at hk <;> simp_all only [zero_ne_one]

theorem deterministic_suffix {C : Train K n w p} (hc : Deterministic C) (t : ℕ) :
    Deterministic (suffix t C) := by
  induction C with
  | nil => trivial
  | cons G C ih =>
    exact ⟨fun x j => partial_row C (G := G) hc.1 x (finSumFinEquiv.symm j),ih hc.2⟩

end Pad

theorem Deterministic.pad {C : Train K n w 1} (hc : Deterministic C) (t : ℕ) :
    Deterministic (C.pad t) := by
  cases C with
  | nil => trivial
  | cons G C =>
    exact ⟨fun x _ => Pad.partial_row C (G := G) hc.1 x (Pad.initial x),
      Pad.deterministic_suffix hc.2 t⟩

theorem Deterministic.run_binary {C : Train K n w p} (h : Deterministic C)
    (x : Coord n) (r : Fin p) : C.run x r 0 = 0 ∨ C.run x r 0 = 1 := by
  induction C with
  | nil => simp [run,Matrix.one_apply,Subsingleton.elim r (0 : Fin 1)]
  | @cons i w p q G C ih =>
    have hr := h.1 (x i) r
    rw [run,Matrix.mul_apply]
    by_cases he : ∃ j, G (x i) r j = 1
    · obtain ⟨j,hj⟩ := he
      have hz (k : Fin q) (_ : k ∈ Finset.univ) (hne : k ≠ j) :
          G (x i) r k * C.run x k 0 = 0 := by
        rw [(hr.1 k).resolve_right (fun hk => hne (hr.2 k j hk hj)),zero_mul]
      rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ _) hz,hj,one_mul]
      exact ih h.2 j
    left
    exact Finset.sum_eq_zero fun k _ => mul_eq_zero_of_left
      ((hr.1 k).resolve_right (fun hk => he ⟨k,hk⟩)) _

end TTOrder.Train
