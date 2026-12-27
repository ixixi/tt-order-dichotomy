module

public import TTOrder.Cost.Local.Chain

/-! Bounds on each coordinate in a certificate for a fixed cut. They
also apply to intermediate bonds, whose dimensions are part of the input. -/

@[expose] public section
namespace TTOrder.Local

open Oracle Fixed Encoding Height
variable {I K : Type} [DecidableEq I] {n : I → ℕ}
  {w : List I} {p j N : ℕ}

def bits (j N : ℕ) :=
  let r := maxRank j N
  max (6*(N*j) + 11) (4*(r*r + 2*(N*j)*r) + 11)

def Small (j N : ℕ) (x : ℚ) := (rationals.put x).length ≤ bits j N

theorem point_size (C : Train ℚ n w p) (h : payload (coefficients C) ≤ N)
    (S : Finset I) (u : Choices n j) (x : LiftIndex j p) :
    Cleared (denom (coefficients C)^j) (2*(N*j)) (point C S u x) := by
  have he (a : Fin j) := (Height.run C (pick S u (x.1 a) a) (x.2 a)).mono
    (Nat.mul_le_mul_left 2 h)
  simpa only [point,Fintype.card_fin,mul_assoc] using Cleared.prod he

theorem short_rational (C : Train ℚ n w p) (S : Finset I)
    (h : payload (coefficients C) ≤ N) (hp : p ≤ N) :
    Short (Small j N) C S j := by
  have hd := pow_pos (denom_pos (coefficients C)) j
  constructor
  · intro u x
    have hm : denom (coefficients C)^j ≤ 2^(N*j) := by
      rw [pow_mul]
      exact Nat.pow_le_pow_left ((denom_bound _).trans (Nat.pow_le_pow_right (by decide) h)) _
    apply ((point_size C h S u x).word hd hm).trans
    exact le_max_of_le_left (by omega)
  · intro r v hi u c he a
    let A : Matrix (Fin r) (LiftIndex j p) ℚ := Matrix.of fun i => point C S (v i)
    have hA : LinearIndependent ℚ A.row := hi
    have hr : r ≤ maxRank j N := by
      have hl := A.rank_le_card_width
      rw [hA.rank_matrix,Fintype.card_fin,lift_width] at hl
      exact hl.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hp j))
    have hc (x : LiftIndex j p) : ∑ i, c i * A i x = point C S u x := by
      simpa only [A,Matrix.of_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
        using congrFun he x
    apply (independent_word hd A (fun i => point_size C h S (v i)) hA _
      (point_size C h S u) c hc a).trans
    exact le_max_of_le_right (Nat.add_le_add_right (Nat.mul_le_mul_left 4
      (Nat.add_le_add (Nat.mul_le_mul hr hr) (Nat.mul_le_mul_left _ hr))) _)

theorem throughout_rational (C : Train ℚ n w p) (S : Finset I)
    (h : payload (coefficients C) ≤ N) (hw : ∀ t ≤ w.length, C.bond t ≤ N) :
    Throughout (Small j N) S j C := by
  induction C with
  | nil =>
    rw [Throughout]
    have h1 := (Cleared.one 0).word (by decide) (c := 0) (by decide)
    apply h1.trans
    exact le_max_of_le_left (by omega)
  | @cons i v p q G C ih =>
    rw [Throughout]
    refine ⟨short_rational _ _ h (hw 0 (Nat.zero_le _)),ih ?_ ?_⟩
    · rw [coefficients,payload_append] at h
      exact (Nat.le_add_left _ _).trans h
    · exact fun t ht => hw (t+1) (Nat.succ_le_succ ht)

theorem throughout_trivial [Field K] (C : Train K n w p) (S : Finset I)
    (P : K → Prop) (h : ∀ x, P x) :
    Throughout P S j C := by
  induction C with
  | nil => exact h 1
  | cons G C ih =>
    rw [Throughout]
    exact ⟨⟨fun _ _ => h _,fun _ _ _ _ _ _ => h _⟩,ih⟩

theorem rational_on_bits {X : Encoding.Input ℚ} {s : Bits}
    (h : Input.decode ratReader s = some X) (S : Finset (Fin X.d)) (b : ℕ) :
    Certified (Small (b+1) s.length) X.train S (b+1) ↔ cutRank X.eval S ≤ b := by
  have hw := (Input.read_bounds ratReader h).2.2.2.1
  exact certified_iff _ X.train S b (List.nodup_finRange _) (fun i => ⟨0,X.positive i⟩)
    (throughout_rational _ S (Height.input_bounds h) (fun t ht => (hw t ht).2))

theorem on_bits [Field K] (c : Code K) {X : Encoding.Input K}
    (M : ℕ) (hm : ∀ x, (c.put x).length ≤ M) (S : Finset (Fin X.d)) (b : ℕ) :
    Certified (fun a => (c.put a).length ≤ M) X.train S (b+1) ↔ cutRank X.eval S ≤ b :=
  certified_iff _ X.train S b (List.nodup_finRange _) (fun i => ⟨0,X.positive i⟩)
    (throughout_trivial _ S _ hm)

end TTOrder.Local
