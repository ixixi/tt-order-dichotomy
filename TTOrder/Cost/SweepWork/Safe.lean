module

public import TTOrder.Cost.SweepWork.Bounds

/-! Bound every scalar in the expression trees of a lifted action,
including the operands of every partial product, then do the same for
the final signed sum. -/

@[expose] public section
namespace TTOrder.SweepWork
open Oracle Encoding Height Elimination

variable {I : Type} [DecidableEq I] {n : I → ℕ} {i : I} {L R : Finset I}
  {p q j N : ℕ} {G : Core ℚ (n i) p q} {u : Probe ℚ j (n i)}

theorem factor_safe (hG : payload (entries G) ≤ N) (hi : n i ≤ N)
    (hu : u ∈ probes n j L R (points j) i)
    (x : LiftIndex j p) (y : Fin j → Fin q) (b : Fin j) :
    Sized (denom (entries G)) (factorSize j N) (factor G u x y b).eval ∧
    (factor G u x y b).Safe (Fits j N) := by
  let f (v : Fin (n i)) : Term ℚ :=
    .mul (u (x.1 b) b v) (.val (G v (x.2 b) (y b)))
  have hD := (denom_bound _).trans (Nat.pow_le_pow_right (by decide) hG)
  have hg (v) : Sized (denom (entries G)) N (G v (x.2 b) (y b)) :=
    ⟨denom_pos _,hD,(core_cleared _ _ _ _).mono hG⟩
  have ht (v) : Sized (denom (entries G)) ((j+j)+N) (f v).eval := by
    have h := (probe_value hu (x.1 b) b v).mul (hg v)
    rw [one_mul] at h
    exact h
  have hl : (enum (Fin (n i))).length ≤ 2^N := by
    rw [enum_size,Fintype.card_fin]
    exact hi.trans Nat.lt_two_pow_self.le
  have hs (l : List (Fin (n i))) (h : l.length ≤ 2^N) :=
    Sized.sum (denom_pos _) (hD.trans (Nat.pow_le_pow_right (by decide)
      (Nat.le_add_left N (j+j)))) ht l h
  constructor
  · rw [factor,Term.eval_sum]
    exact hs _ hl
  apply Term.sum_safe
  · intro v
    exact ⟨(ht v).fits (by unfold magnitude factorSize; omega),probe_safe hu _ _ _ _,
      (hg v).fits (by unfold magnitude factorSize; omega)⟩
  exact fun l h => (hs l (h.trans hl)).fits (by unfold magnitude factorSize; omega)

theorem product_safe (hG : payload (entries G) ≤ N) (hi : n i ≤ N)
    (hu : u ∈ probes n j L R (points j) i)
    (x : LiftIndex j p) (y : Fin j → Fin q) :
    Sized (denom (entries G)^j) (factorSize j N * j) (product G u x y).eval ∧
    (product G u x y).Safe (Fits j N) := by
  have ht := factor_safe hG hi hu x y
  have hD : denom (entries G) ≤ 2^factorSize j N :=
    (denom_bound _).trans (Nat.pow_le_pow_right (by decide)
      (hG.trans (Nat.le_add_right _ _)))
  have hs := Sized.prod (denom_pos _) hD (fun b => (ht b).1)
  constructor
  · rw [product,Term.eval_prod]
    have hp := hs (enum (Fin j))
    rw [enum_size,Fintype.card_fin] at hp
    exact hp
  apply Term.prod_safe _ (fun b => (ht b).2)
  intro l h
  rw [enum_size,Fintype.card_fin] at h
  refine (hs l).fits ((Nat.mul_le_mul_left _ h).trans ?_)
  unfold magnitude
  omega

theorem entry_safe (hG : payload (entries G) ≤ N) (hi : n i ≤ N) (hq : q ≤ N)
    (hu : u ∈ probes n j L R (points j) i) {v : LiftState ℚ j q} {D : ℕ}
    (hd : 0 < D) (hs : D ≤ 2^rowBits j N N) (hv : good D (rowBits j N N) v)
    (x : LiftIndex j p) : (entry G u v x).Safe (Fits j N) := by
  have hD : denom (entries G) ≤ 2^factorSize j N :=
    (denom_bound _).trans (Nat.pow_le_pow_right (by decide)
      (hG.trans (Nat.le_add_right _ _)))
  have hd' : 0 < denom (entries G)^j*D := Nat.mul_pos (Nat.pow_pos (denom_pos _)) hd
  have hs' : denom (entries G)^j*D ≤ 2^(factorSize j N*j + rowBits j N N) := by
    rw [pow_add,pow_mul]
    exact Nat.mul_le_mul (Nat.pow_le_pow_left hD _) hs
  have ht := product_safe hG hi hu x
  have hy (y : Fin j → Fin q) : Sized D (rowBits j N N) (v (x.1,y)) := ⟨hd,hs,hv _⟩
  have hz (y) := (ht y).1.mul (hy y)
  apply Term.sum_safe
  · intro y
    exact ⟨(hz y).fits (by unfold magnitude; omega),(ht y).2,
      (hy y).fits (by unfold magnitude; omega)⟩
  intro l h
  rw [enum_size,Fintype.card_fun,Fintype.card_fin,Fintype.card_fin] at h
  have hl : l.length ≤ 2^(N*j) := by
    rw [pow_mul]
    exact h.trans (Nat.pow_le_pow_left (hq.trans Nat.lt_two_pow_self.le) _)
  exact (Sized.sum hd' hs' hz l hl).fits (by unfold magnitude; omega)

theorem signed_safe {X : Type} (S : X → ℤˣ) (l : List X) (hl : l.length ≤ 2^(j*j))
    {f : X → ℚ} {D : ℕ} (hd : 0 < D) (hs : D ≤ 2^rowBits j N N)
    (hv : ∀ i, Cleared D (rowBits j N N) (f i)) :
    (Term.sum l fun i => .mul (.val (↑(↑(S i) : ℤ) : ℚ)) (.val (f i))).Safe (Fits j N) := by
  have hh (σ : X) := Sized.unit (Cleared.sign (S σ))
  have ht (σ) : Sized D (rowBits j N N) (f σ) := ⟨hd,hs,hv _⟩
  have hz (σ) := (hh σ).mul (ht σ)
  simp only [one_mul,zero_add] at hz
  apply Term.sum_safe
  · exact fun σ => ⟨(hz σ).fits (by unfold magnitude; omega),
      (hh σ).fits (Nat.zero_le _),(ht σ).fits (by unfold magnitude; omega)⟩
  exact fun a h => (Sized.sum hd hs hz a (h.trans hl)).fits (by unfold magnitude; omega)

structure Checked (P : ℚ → Prop) (t : Term ℚ) : Prop where
  tree : t.Safe P

def FinalSafe (j N : ℕ) (v : LiftState ℚ j 1) := Checked (Fits j N) (terminal v)

theorem terminal_safe {v : LiftState ℚ j 1} {D : ℕ}
    (hd : 0 < D) (hs : D ≤ 2^rowBits j N N) (hv : good D (rowBits j N N) v) :
    FinalSafe j N v := by
  constructor
  have h : (enum (Equiv.Perm (Fin j))).length ≤ 2^(j*j) := by
    rw [enum_size,Fintype.card_perm,Fintype.card_fin,pow_mul]
    exact (Nat.factorial_le_pow _).trans (Nat.pow_le_pow_left Nat.lt_two_pow_self.le _)
  unfold terminal
  generalize enum (Equiv.Perm (Fin j)) = perms at h ⊢
  exact signed_safe (j := j) (N := N) (f := fun σ => v (σ,fun _ => 0))
    (fun σ => Equiv.Perm.sign σ) perms h hd hs (fun σ => hv (σ,fun _ => 0))

end TTOrder.SweepWork
