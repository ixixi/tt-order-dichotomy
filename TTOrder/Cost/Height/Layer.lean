module

public import TTOrder.Cost.Height.Arithmetic
public import TTOrder.Cost.Oracle.Contract

/-! Charge each layer to the bits of its own list of entries, including
repetitions. The product of the layer denominators works simultaneously
for every assignment of the axes and for every integral probe. -/

@[expose] public section
namespace TTOrder.Height

open Encoding

def denom (l : List ℚ) : ℕ := (l.map Rat.den).prod

def payload (l : List ℚ) := (l.flatMap rationals.put).length

theorem denom_append (xs ys : List ℚ) :
    denom (xs ++ ys) = denom xs * denom ys := by simp [denom]

theorem payload_append (xs ys : List ℚ) :
    payload (xs ++ ys) = payload xs + payload ys := by simp [payload]

theorem size_entry (x : ℚ) :
    x.den ≤ 2^(rationals.put x).length ∧
    Cleared x.den (rationals.put x).length x := by
  rw [rational_length,Nat.size_eq_bits_len,Nat.size_eq_bits_len]
  have aux (a : ℕ) : a ≤ 2^(a+1).size :=
    Nat.le_of_succ_le (Nat.lt_size_self _).le
  refine ⟨(aux _).trans (Nat.pow_le_pow_right (by decide) (by omega)),x.num,?_,?_⟩
  · rw [mul_comm,Rat.mul_den_eq_num]
  exact (aux _).trans (Nat.pow_le_pow_right (by decide) (by omega))

theorem denom_pos (l : List ℚ) : 0 < denom l := by
  induction l with
  | nil => exact Nat.zero_lt_one
  | cons x l ih => exact Nat.mul_pos x.den_pos ih

theorem denom_bound (l : List ℚ) : denom l ≤ 2^payload l := by
  induction l with
  | nil => exact Nat.le_refl 1
  | cons x l ih =>
    rw [payload,List.flatMap_cons,List.length_append,pow_add]
    exact Nat.mul_le_mul (size_entry x).1 ih

theorem cleared_unit {D b : ℕ} (h : D ≤ 2^b) : Cleared D b 1 :=
  ⟨D,by simp,by simpa⟩

theorem entry_cleared {l : List ℚ} {q : ℚ} (h : q ∈ l) :
    Cleared (denom l) (payload l) q := by
  induction l with
  | nil => contradiction
  | cons x l ih =>
    change Cleared (x.den * denom l) _ _
    rw [payload,List.flatMap_cons,List.length_append]
    rcases List.mem_cons.mp h with rfl|h
    · simpa only [mul_one,payload] using (size_entry q).2.mul (cleared_unit (denom_bound l))
    simpa only [one_mul,payload] using (cleared_unit (size_entry x).1).mul (ih h)

variable {I : Type} {n : I → ℕ} {w : List I} {p q m b : ℕ}

theorem core_cleared (G : Core ℚ m p q) (x : Fin m) (i : Fin p) (j : Fin q) :
    Cleared (denom (entries G)) (payload (entries G)) (G x i j) :=
  entry_cleared (entry_mem G x i j)

theorem layer_count (G : Core ℚ m p q) (i : Fin p) :
    Fintype.card (Fin q × Fin m) ≤ 2 ^ payload (entries G) := by
  rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin,mul_comm]
  have h : m * q ≤ (entries G).length := by
    rw [entries_length]
    exact Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (Fin.pos i))
  exact (h.trans (word_count rationals.pos _)).trans Nat.lt_two_pow_self.le

/-- All suffix products. The factor two accounts for the sizes of
the entries and for the number of summands in each layer. -/
theorem weighted (C : Train ℚ n w p) (z : Covectors ℚ n)
    (hz : ∀ i ∈ w, ∀ a, Cleared 1 b (z i a)) (r : Fin p) :
    Cleared (denom (coefficients C)) (2*payload (coefficients C) + b*w.length)
      (C.weighted z r 0) := by
  induction C with
  | nil =>
    have e : r = 0 := Subsingleton.elim _ _
    rw [Train.weighted,e,Matrix.one_apply_eq]
    exact Cleared.one _
  | @cons i v p t G C ih =>
    have hC := ih (fun a ha => hz a (List.mem_cons_of_mem _ ha))
    let f := fun u : Fin t × Fin (n i) => (z i u.2 * G u.2 r u.1) * C.weighted z u.1 0
    have e : (Train.cons G C).weighted z r 0 = ∑ u, f u := by
      rw [Train.weighted,Matrix.mul_apply,Fintype.sum_prod_type]
      simp only [Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,Finset.sum_mul,f]
    rw [e,coefficients,denom_append,payload_append,List.length_cons]
    have h (u : Fin t × Fin (n i)) :
        Cleared (denom (entries G) * denom (coefficients C))
          ((b + payload (entries G)) + (2 * payload (coefficients C) + b*v.length)) (f u) := by
      have a := (hz i List.mem_cons_self u.2).mul (core_cleared G u.2 r u.1)
      rw [one_mul] at a
      exact a.mul (hC u.1)
    exact (Cleared.sum h (layer_count G r)).mono (by rw [Nat.mul_succ]; omega)

theorem run (C : Train ℚ n w p) (x : Coord n) (r : Fin p) :
    Cleared (denom (coefficients C)) (2*payload (coefficients C)) (C.run x r 0) := by
  let z : Covectors ℚ n := fun i => deltaAt (n := n) (i := i) (x i)
  have hz (i : I) (_ : i ∈ w) (a : Fin (n i)) : Cleared 1 0 (z i a) := by
    unfold z deltaAt
    split
    · exact Cleared.one _
    exact Cleared.zero _ _
  simpa only [z,Train.weighted_delta,zero_mul,add_zero] using weighted C z hz r

end TTOrder.Height
