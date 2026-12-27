module

public import TTOrderMachine.Pack
public import TTOrder.Cost.Fixed.Legal
public import Mathlib.Algebra.Polynomial.Eval.Defs

/-! The order uses unary positions. The alphabet of core descriptions
depends only on the width. -/

@[expose] public section
namespace TTOrder.Fixed

open Cslib.Encoding Turing.MultiTapeTM

noncomputable def witnessBound (D W : ℕ) : Polynomial ℕ :=
  let n := Polynomial.X
  2 * (2 * (n * Polynomial.C (Nat.card (Letter D W))) + n) + 1 + (2 * (n*n) + n)

theorem list_length_bound {A : Type} (e : A ↪ List Bool) (x : List A)
    (m : ℕ) (h : ∀ a ∈ x, (e a).length ≤ m) :
    (encList e x).length ≤ 2 * (x.length * m) + x.length := by
  rw [Cslib.Encoding.length_encList]
  apply Nat.add_le_add_right
  apply Nat.mul_le_mul_left
  induction x with
  | nil => simp
  | cons a x ih =>
    rw [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul,Nat.add_comm]
    exact Nat.add_le_add (ih fun i hi => h i (by simp [hi])) (h a (by simp))

theorem witness_length {D W : ℕ} (u : List (Letter D W)) (p : List ℕ)
    (hv : valid u.length p = true) {n : ℕ} (hu : u.length ≤ n) :
    (encProd (encList (encFinite (Letter D W))) (encList encUnary) (u,p)).length ≤
      (witnessBound D W).eval n := by
  have hp := (valid_iff _ _).mp hv
  have hl : p.length ≤ n := by simpa [hp.length_eq] using hu
  have ha := list_length_bound (encFinite (Letter D W)) u (Nat.card (Letter D W))
    (fun i _ => (length_encFinite_lt i).le)
  have hb := list_length_bound encUnary p n (by
    intro i hi
    rw [encUnary_apply,List.length_replicate]
    exact (List.mem_range.mp (hp.mem_iff.mp hi)).le.trans hu)
  rw [length_encProd]
  simp only [witnessBound,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,
    Polynomial.eval_X,Polynomial.eval_one,Polynomial.eval_ofNat]
  exact Nat.add_le_add (Nat.add_le_add_right (Nat.mul_le_mul_left 2
    (ha.trans (Nat.add_le_add (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right _ hu)) hu))) 1)
    (hb.trans (Nat.add_le_add (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right n hl)) hl))

end TTOrder.Fixed
