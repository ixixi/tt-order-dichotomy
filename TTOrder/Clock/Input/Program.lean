module

public import TTOrder.Clock.Input.State
public import TTOrder.TT

/-! Compile a sequence of partial deterministic transitions directly into
a train. The invariant states the residual acceptance test for every row. -/

@[expose] public section
namespace TTOrder.Input

variable {I : Instance} {K : Type} [Field K] {w : List (Axis I)} {p q : ℕ}

abbrev BinaryTrain (K : Type) {I : Instance} (w : List (Axis I)) (p : ℕ) :=
  Train K (fun _ : Axis I => 2) w p

/-- Each physical slice has binary entries and at most one 1 in each row. -/
def Deterministic : {w : List (Axis I)} → {p : ℕ} → BinaryTrain K w p → Prop
  | _, _, .nil => True
  | _, _, .cons G C =>
      (∀ b i j, G b i j = 0 ∨ G b i j = 1) ∧
      (∀ b i j k, G b i j = 1 → G b i k = 1 → j = k) ∧ Deterministic C

structure Program (K : Type) [Field K] {I : Instance} (w : List (Axis I)) (p : ℕ)
    (ok : Fin p → Bits I → Prop) where
  train : BinaryTrain K w p
  det : Deterministic train
  bound : ∀ t ≤ w.length, 0 < train.bond t ∧ train.bond t ≤ 6
  spec : ∀ i x, (ok i x → train.run x i 0 = 1) ∧ (¬ok i x → train.run x i 0 = 0)

namespace Program

variable {P : Fin p → Bits I → Prop} {Q : Fin q → Bits I → Prop}

def done (K : Type) [Field K] (I : Instance) :
    Program K ([] : List (Axis I)) 1 (fun _ _ => True) where
  train := .nil
  det := trivial
  bound := by rintro (_ | t) _ <;> simp [Train.bond]
  spec := by intro i x; simp [Train.run, Matrix.one_apply, Subsingleton.elim i (0 : Fin 1)]

def step (a : Axis I) (hp : 0 < p ∧ p ≤ 6)
    (R : Bit → Fin p → Fin q → Prop) [∀ b i j, Decidable (R b i j)]
    (hd : ∀ b i j k, R b i j → R b i k → j = k)
    (tail : Program K w q Q)
    (he : ∀ i x, P i x ↔ ∃ j, R (x a) i j ∧ Q j x) : Program K (a :: w) p P where
  train := .cons (fun b => Matrix.of fun i j => if R b i j then 1 else 0) tail.train
  det := by
    refine ⟨?_, ?_, tail.det⟩
    · intro b i j
      simp only [Matrix.of_apply]
      split <;> simp
    · intro b i j k
      simp only [Matrix.of_apply]
      by_cases hj : R b i j
      · by_cases hk : R b i k
        · exact fun _ _ => hd b i j k hj hk
        · simp [hk]
      · simp [hj]
  bound := by
    rintro (_ | t) ht
    · exact hp
    · exact tail.bound t (Nat.succ_le_succ_iff.mp ht)
  spec := by
    intro i x
    rw [he, Train.run, Matrix.mul_apply]
    simp only [Matrix.of_apply]
    constructor
    · rintro ⟨j, hj, hq⟩
      rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ j), ite_eq_left hj, one_mul]
      · exact (tail.spec j x).1 hq
      · intro k _ hne
        rw [ite_eq_right (fun hk => hne (hd _ _ _ _ hk hj)), zero_mul]
    · intro hn
      apply Finset.sum_eq_zero
      intro j _
      split
      · rename_i hj
        exact (one_mul _).trans ((tail.spec j x).2 fun hq => hn ⟨j, hj, hq⟩)
      · exact zero_mul _

def save (a : Axis I) (hp : 0 < p ∧ p ≤ 6) (f : Bit → Fin p → Fin q)
    (tail : Program K w q Q) (he : ∀ i x, P i x ↔ Q (f (x a) i) x) :
    Program K (a :: w) p P :=
  step a hp (fun b i j => f b i = j) (fun _ _ _ _ hj hk => hj.symm.trans hk) tail
    (by intro i x; simpa using he i x)

end Program

end TTOrder.Input
