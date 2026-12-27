module

public import TTOrder.Cost.Encoding.Input
public import Mathlib.Data.Nat.Size

/-! Integer size bounds with an explicit common denominator. The numerator
need not be reduced, so these bounds apply before cancellation. -/

@[expose] public section
namespace TTOrder.Height

open Encoding
variable {D E b c : ℕ} {x y : ℚ}

/-- Multiplication by D gives an integer of absolute value at most 2^b. -/
def Cleared (D b : ℕ) (x : ℚ) : Prop := ∃ z : ℤ, (z : ℚ) = D * x ∧ z.natAbs ≤ 2 ^ b

theorem Cleared.zero (D b : ℕ) : Cleared D b 0 := ⟨0,by simp,by simp⟩

theorem Cleared.one (b : ℕ) : Cleared 1 b 1 :=
  ⟨1,by simp, Nat.one_le_two_pow⟩

theorem Cleared.mono (hx : Cleared D b x) (h : b ≤ c) : Cleared D c x := by
  obtain ⟨z,hz,hs⟩ := hx
  exact ⟨z,hz,hs.trans (Nat.pow_le_pow_right (by decide) h)⟩

theorem Cleared.mul (hx : Cleared D b x) (hy : Cleared E c y) :
    Cleared (D * E) (b + c) (x * y) := by
  obtain ⟨z,hz,hs⟩ := hx
  obtain ⟨u,hu,ht⟩ := hy
  refine ⟨z*u,?_,?_⟩
  · rw [Int.cast_mul,hz,hu,Nat.cast_mul,mul_mul_mul_comm]
  rw [Int.natAbs_mul,pow_add]
  exact Nat.mul_le_mul hs ht

theorem Cleared.sum {ι : Type} [Fintype ι] {f : ι → ℚ}
    (hf : ∀ i, Cleared D b (f i)) (hn : Fintype.card ι ≤ 2 ^ c) :
    Cleared D (c + b) (∑ i, f i) := by
  unfold Cleared at hf
  choose z hz hs using hf
  refine ⟨∑ i, z i,?_,?_⟩
  · simp only [Int.cast_sum,hz,Finset.mul_sum]
  rw [pow_add]
  apply (Int.natAbs_sum_le _ z).trans
  apply (Finset.sum_le_card_nsmul _ _ (2^b) fun i _ => hs i).trans
  rw [Finset.card_univ,smul_eq_mul]
  exact Nat.mul_le_mul_right _ hn

theorem Cleared.prod {ι : Type} [Fintype ι] {f : ι → ℚ}
    (hf : ∀ i, Cleared D b (f i)) :
    Cleared (D ^ Fintype.card ι) (b * Fintype.card ι) (∏ i, f i) := by
  unfold Cleared at hf
  choose z hz hs using hf
  refine ⟨∏ i, z i,?_,?_⟩
  · simp only [Int.cast_prod,hz,Finset.prod_mul_distrib,Finset.prod_const,
      Finset.card_univ,Nat.cast_pow]
  rw [Int.natAbs_prod,pow_mul]
  simpa only [Finset.card_univ] using
    Finset.prod_le_pow_card Finset.univ (fun i => (z i).natAbs) (2^b) fun i _ => hs i

theorem Cleared.sign (u : ℤˣ) : Cleared 1 0 ((u : ℤ) : ℚ) := by
  refine ⟨u,by simp,?_⟩
  rcases Int.units_eq_one_or u with rfl|rfl <;> simp

/-- Leibniz's formula bounds a minor with entries over one denominator,
including the case of a zero by zero minor. -/
theorem Cleared.det {r : ℕ} {M : Matrix (Fin r) (Fin r) ℚ}
    (hM : ∀ i k, Cleared D b (M i k)) :
    Cleared (D^r) (r*r + b*r) M.det := by
  rw [Matrix.det_apply']
  apply Cleared.sum
  · intro σ
    have h := (Cleared.sign (Equiv.Perm.sign σ)).mul (Cleared.prod (fun i => hM (σ i) i))
    simpa only [one_mul,zero_add,Fintype.card_fin] using h
  rw [Fintype.card_perm,Fintype.card_fin,pow_mul]
  exact (Nat.factorial_le_pow _).trans (Nat.pow_le_pow_left Nat.lt_two_pow_self.le _)

theorem Cleared.reduced (hx : Cleared D b x) (hD : 0 < D) :
    x.num.natAbs ≤ 2^b ∧ x.den ≤ D := by
  obtain ⟨z,hz,hs⟩ := hx
  have hd : (D : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hD.ne'
  have he : x = Rat.divInt z D := by
    rw [Rat.divInt_eq_div,Int.cast_natCast,hz,mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr hD.ne')]
  rw [he]
  refine ⟨?_,?_⟩
  · by_cases h : z = 0
    · simp [h]
    exact (Int.natAbs_le_of_dvd_ne_zero (Rat.num_dvd z hd) h).trans hs
  simpa using Int.natAbs_le_of_dvd_ne_zero (Rat.den_dvd z D) hd

theorem bits_succ_le {m : ℕ} (h : m ≤ 2^b) : (m+1).bits.length ≤ b+2 := by
  rw [Nat.size_eq_bits_len,Nat.size_le,pow_add]
  have : 0 < 2^b := Nat.pow_pos (by decide)
  omega

/-- The existing rational code stores the sign and frames the two
positive binary words for the numerator magnitude and denominator. -/
theorem Cleared.word (hx : Cleared D b x) (hD : 0 < D) (h : D ≤ 2^c) :
    (rationals.put x).length ≤ 2*b + 2*c + 11 := by
  obtain ⟨hn,hd⟩ := hx.reduced hD
  rw [rational_length]
  have := bits_succ_le hn
  have := bits_succ_le (hd.trans h)
  omega

end TTOrder.Height
