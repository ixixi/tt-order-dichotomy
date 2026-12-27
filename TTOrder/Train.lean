module

public import TTOrder.Contraction
public import TTOrder.Walk

/-! A train in physical order w. Each constructor stores the matrices of one
physical core. The right boundary has size one by construction. -/

@[expose] public section
namespace TTOrder

variable {I K : Type} {n : I → ℕ} {p q : ℕ} {w : List I}

inductive Train (K : Type) (n : I → ℕ) : List I → ℕ → Type where
  | nil : Train K n [] 1
  | cons {i : I} {v : List I} {s t : ℕ}
      (G : Fin (n i) → Matrix (Fin s) (Fin t) K) (rest : Train K n v t) : Train K n (i :: v) s

namespace Train

/-- Bond after t axes, with the final bond repeated beyond the end. -/
def bond : {w : List I} → {p : ℕ} → Train K n w p → ℕ → ℕ
  | _, p, _, 0 => p
  | _, _, .nil, _ + 1 => 1
  | _, _, .cons _ C, t + 1 => C.bond t

variable [Field K]

def run (x : Coord n) : {w : List I} → {p : ℕ} → Train K n w p → Matrix (Fin p) (Fin 1) K
  | _, _, .nil => 1
  | _, _, .cons (i := i) G C => G (x i) * C.run x

def eval (C : Train K n w 1) : Tensor K n := fun x => C.run x 0 0

theorem run_congr (C : Train K n w p) {x y : Coord n} (h : ∀ i ∈ w, x i = y i) :
    C.run x = C.run y := by
  induction C with
  | nil => rfl
  | @cons i v s t G C ih =>
    rw [run, run, h i List.mem_cons_self, ih (fun j hj => h j (List.mem_cons_of_mem _ hj))]

/-- At a given bond the prefix and suffix products use disjoint lists of slices. -/
theorem factor (C : Train K n w p) (t : ℕ) :
    ∃ (A : Coord n → Matrix (Fin p) (Fin (C.bond t)) K)
      (B : Coord n → Matrix (Fin (C.bond t)) (Fin 1) K),
      (∀ x, C.run x = A x * B x) ∧
      (∀ x y, (∀ i ∈ w.take t, x i = y i) → A x = A y) ∧
      (∀ x y, (∀ i ∈ w.drop t, x i = y i) → B x = B y) := by
  induction C generalizing t with
  | nil =>
    cases t <;> simp only [bond, run] <;> exact ⟨fun _ => 1, fun _ => 1, fun _ => (Matrix.one_mul _).symm,
      fun _ _ _ => rfl, fun _ _ _ => rfl⟩
  | @cons i v s q G C ih =>
    cases t with
    | zero =>
      simp only [bond]
      exact ⟨fun _ => 1, fun x => (cons G C).run x, fun _ => (Matrix.one_mul _).symm,
        fun _ _ _ => rfl, fun _ _ h => run_congr _ h⟩
    | succ t =>
      simp only [bond]
      obtain ⟨A, B, h, ha, hb⟩ := ih t
      refine ⟨fun x => G (x i) * A x, B, ?_, ?_, ?_⟩
      · intro x
        rw [run, h]
        exact (Matrix.mul_assoc _ _ _).symm
      · intro x y he
        dsimp only
        rw [he i (by simp), ha x y (fun j hj => he j (by simp [hj]))]
      · exact fun x y he => hb x y (by simpa using he)

variable [DecidableEq I] [Fintype I]

theorem cutRank_le_bond (C : Train K n w 1) (hn : w.Nodup) (t : ℕ) :
    cutRank C.eval (w.take t).toFinset ≤ C.bond t := by
  classical
  by_cases h : Nonempty (Coord n)
  case neg =>
    have he : C.eval = 0 := funext fun x => (h ⟨x⟩).elim
    rw [he, cutRank_zero]
    exact Nat.zero_le _
  obtain ⟨z⟩ := h
  obtain ⟨A, B, hab, ha, hb⟩ := C.factor t
  let S := (w.take t).toFinset
  let e := joinCells n S
  let L : Matrix (Cells n S) (Fin (C.bond t)) K :=
    Matrix.of fun a k => A (e (a, e.symm z |>.2)) 0 k
  let R : Matrix (Fin (C.bond t)) (OtherCells n S) K :=
    Matrix.of fun k b => B (e ((e.symm z).1, b)) k 0
  have hd : (w.take t ++ w.drop t).Nodup := by simpa using hn
  have he : flatten C.eval S = L * R := by
    ext a b
    change C.run (e (a,b)) 0 0 = _
    have hL : A (e (a,b)) = A (e (a, (e.symm z).2)) := by
      apply ha
      intro i hi
      have hs : i ∈ S := List.mem_toFinset.mpr hi
      simp [e, joinCells, hs]
    have hR : B (e (a,b)) = B (e ((e.symm z).1, b)) := by
      apply hb
      intro i hi
      have hs : i ∉ S := fun hm => List.disjoint_left.mp hd.disjoint (List.mem_toFinset.mp hm) hi
      simp [e, joinCells, hs]
    rw [hab, hL, hR]
    rfl
  unfold cutRank
  rw [he]
  exact (Matrix.rank_mul_le_left _ _).trans (by simpa using L.rank_le_card_width)

end Train

end TTOrder
