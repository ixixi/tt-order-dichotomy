module

public import TTOrder.Cost.Recover.Cost
public import TTOrder.Cost.Height

/-! From a common denominator for original tensor entries, the same
linear numerator bound works for all intermediate values in the two
determinants and the final quotient. -/

@[expose] public section
namespace TTOrder.Recover
open Encoding Height SweepWork

variable {D r b N m : ℕ} {x : ℚ}

def Short (N b : ℕ) (x : ℚ) := (rationals.put x).length ≤ coreBits N b

theorem short (h : Sized D m x) (hm : m ≤ b*b+2*N*b) : Short N b x := by
  unfold Short coreBits
  exact (h.num.word h.pos h.small).trans (by omega)

theorem safe_product {f : Fin r → ℚ} (hb : r ≤ b) (hb' : 1 ≤ b)
    (hd : 0 < D) (hD : D ≤ 2^N) (hf : ∀ i, Cleared D (2*N) (f i)) :
    let t := Term.prod (enum (Fin r)) fun i => Term.val (f i)
    Sized (D^r) (2*N*r) t.eval ∧ t.Safe (Short N b) := by
  have hs : D ≤ 2^(2*N) := hD.trans (Nat.pow_le_pow_right (by decide) (by omega))
  have h (i) : Sized D (2*N) (f i) := ⟨hd,hs,hf i⟩
  have ht := Sized.prod hd hs h
  constructor
  · rw [Term.eval_prod]
    have he := ht (enum (Fin r))
    rw [enum_size,Fintype.card_fin] at he
    exact he
  apply Term.prod_safe
  · exact fun i => short (h i) ((Nat.le_mul_of_pos_right _ hb').trans (Nat.le_add_left _ _))
  intro l hl
  rw [enum_size,Fintype.card_fin] at hl
  exact short (ht l) ((Nat.mul_le_mul_left _ (hl.trans hb)).trans (Nat.le_add_left _ _))

theorem safe_series {X : Type} {f : X → Fin r → ℚ} (sign : X → ℤˣ)
    (l : List X) (hl : l.length ≤ 2^(b*b)) (hb : r ≤ b) (hb' : 1 ≤ b)
    (hd : 0 < D) (hD : D ≤ 2^N) (hf : ∀ x i, Cleared D (2*N) (f x i)) :
    (Term.sum l fun σ => .mul (.val (↑(↑(sign σ) : ℤ) : ℚ))
      (Term.prod (enum (Fin r)) fun i => .val (f σ i))).Safe (Short N b) := by
  have ht (x) := safe_product hb hb' hd hD (hf x)
  have hu (x) := Sized.unit (Cleared.sign (sign x))
  have hv (x) := (hu x).mul (ht x).1
  simp only [one_mul,zero_add] at hv
  have hs : D^r ≤ 2^(2*N*r) := by
    rw [pow_mul]
    exact Nat.pow_le_pow_left (hD.trans (Nat.pow_le_pow_right (by decide) (by omega))) _
  have he := Nat.mul_le_mul_left (2*N) hb
  apply Term.sum_safe
  · exact fun x => ⟨short (hv x) (by omega),short (hu x) (Nat.zero_le _),(ht x).2⟩
  intro s h
  exact short (Sized.sum (Nat.pow_pos hd) hs hv s (h.trans hl)) (by omega)

theorem det_safe {M : Matrix (Fin r) (Fin r) ℚ} (hb : r ≤ b) (hb' : 1 ≤ b)
    (hd : 0 < D) (hD : D ≤ 2^N) (hm : ∀ i k, Cleared D (2*N) (M i k)) :
    Checked (Short N b) (detTerm M) := by
  have hl : (enum (Equiv.Perm (Fin r))).length ≤ 2^(b*b) := by
    rw [enum_size,Fintype.card_perm,Fintype.card_fin,pow_mul]
    exact (Nat.factorial_le hb).trans
      ((Nat.factorial_le_pow _).trans (Nat.pow_le_pow_left Nat.lt_two_pow_self.le _))
  constructor
  unfold detTerm
  generalize enum (Equiv.Perm (Fin r)) = perms at hl ⊢
  exact safe_series (f := fun σ i => M (σ i) i) (fun σ => Equiv.Perm.sign σ) perms hl hb hb'
    hd hD (fun σ i => hm (σ i) i)

private theorem certified_div {u v : Term ℚ} (hu : Checked (Short N b) u) (hv : Checked (Short N b) v)
    (h : Short N b (Term.div u v).eval) : Checked (Short N b) (Term.div u v) :=
  ⟨⟨h,hu.tree,hv.tree⟩⟩

theorem quotient_safe {M : Matrix (Fin r) (Fin r) ℚ} {v : Fin r → ℚ}
    (hb : r ≤ b) (hb' : 1 ≤ b) (hd : 0 < D) (hD : D ≤ 2^N)
    (hm : ∀ i k, Cleared D (2*N) (M i k)) (hv : ∀ i, Cleared D (2*N) (v i))
    (hn : M.det ≠ 0) (a : Fin r) :
    Short N b (quotient M v a).eval ∧ Checked (Short N b) (quotient M v a) := by
  have hh (i k) : Cleared D (2*N) (M.updateCol a v i k) := by
    rw [Matrix.updateCol_apply]
    split
    · exact hv i
    exact hm i k
  have h : Short N b (quotient M v a).eval := by
    rw [quotient,Term.eval,det_eval,det_eval]
    exact (ratio_word (Cleared.det hh) (Cleared.det hm) (Nat.pow_pos hd) hn).trans
      (Nat.add_le_add_right (Nat.mul_le_mul_left _
        (Nat.add_le_add (Nat.mul_le_mul hb hb) (Nat.mul_le_mul_left _ hb))) _)
  exact ⟨h,certified_div (det_safe hb hb' hd hD hh) (det_safe hb hb' hd hD hm) h⟩

end TTOrder.Recover
