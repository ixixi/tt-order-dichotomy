module

public import TTOrder.Cost.Point
public import TTOrder.Cost.SweepWork.Bounds

/-! Word lengths include the partial sums before a suffix vector has
been completed. The full scalar output has the smaller entry bound. -/

@[expose] public section
namespace TTOrder.Point
open SweepWork Encoding Height
variable {I : Type} {n : I → ℕ} {w : List I} {m p q N : ℕ}

def Small (N : ℕ) (x : ℚ) := (rationals.put x).length ≤ 16*N+11

theorem small_of_sized {D a : ℕ} {x : ℚ} (h : Sized D a x) (ha : a ≤ 4*N) : Small N x :=
  (h.num.word h.pos h.small).trans (by omega)

theorem safe_cell (G : Core ℚ m p q) (a : Fin m)
    (x : Coord n) (C : Train ℚ n w q) (r : Fin p)
    (hg : payload (entries G) ≤ N) (hc : payload (coefficients C) ≤ N) (hq : q ≤ N) :
    (cell G a (vec x C).1 r).Safe (Small N) := by
  let D := denom (entries G)
  let E := denom (coefficients C)
  have hd : D ≤ 2^N := (denom_bound _).trans (Nat.pow_le_pow_right (by decide) hg)
  have he : E ≤ 2^(2*N) := (denom_bound _).trans (Nat.pow_le_pow_right (by decide) (by omega))
  have A (i : Fin q) : Sized D N (G a r i) :=
    ⟨denom_pos _,hd,(core_cleared G a r i).mono hg⟩
  have B (i : Fin q) : Sized E (2*N) ((vec x C).1 i) := by
    rw [vec_eq]
    exact ⟨denom_pos _,he,(Height.run C x i).mono (by omega)⟩
  apply Term.sum_safe
  · intro i
    exact ⟨small_of_sized ((A i).mul (B i)) (by omega),
      small_of_sized (A i) (by omega),small_of_sized (B i) (by omega)⟩
  · intro l hl
    rw [List.length_finRange] at hl
    have hh : D*E ≤ 2^(N+2*N) := by rw [pow_add]; exact Nat.mul_le_mul hd he
    have hs := Sized.sum (Nat.mul_pos (denom_pos _) (denom_pos _)) hh
      (fun i => (A i).mul (B i)) l (hl.trans (hq.trans (Nat.lt_two_pow_self).le))
    exact small_of_sized hs (by omega)

def Safe (N : ℕ) (x : Coord n) :
    {w : List I} → {p : ℕ} → Train ℚ n w p → Prop
  | _,_,.nil => Small N 1
  | _,_,.cons (i := i) G C =>
    Safe N x C ∧ ∀ r, (cell G (x i) (vec x C).1 r).Safe (Small N)

theorem safe (C : Train ℚ n w p) (x : Coord n) (hc : payload (coefficients C) ≤ N)
    (hw : ∀ t ≤ w.length, C.bond t ≤ N) : Safe N x C := by
  induction C with
  | nil => exact small_of_sized (Sized.unit (Cleared.one 0)) (Nat.zero_le _)
  | @cons i w p q G C ih =>
    have hw' (t : ℕ) (ht : t ≤ w.length) : C.bond t ≤ N := hw (t+1) (Nat.succ_le_succ ht)
    have hq : q ≤ N := by simpa only [Train.bond] using hw' 0 (Nat.zero_le _)
    rw [coefficients,payload_append] at hc
    rw [Safe]
    exact ⟨ih (by omega) hw',fun r => safe_cell G (x i) x C r (by omega) (by omega) hq⟩

theorem on_bits {s : Bits} {X : Input ℚ} (h : Input.decode ratReader s = some X)
    (x : Coord X.n) :
    (eval X.train x).1 = X.eval x ∧ (eval X.train x).2 ≤ ops s.length s.length ∧
    Safe s.length x X.train ∧ (rationals.put (X.eval x)).length ≤ 6*s.length+11 := by
  obtain ⟨hd,_,_,hw,_⟩ := Input.read_bounds ratReader h
  obtain ⟨hp,he,hc⟩ := input_tensor h
  refine ⟨eval_eq _ _,(eval_cost _ (fun t ht => (hw t ht).2) x).trans ?_,
    safe _ _ (input_bounds h) (fun t ht => (hw t ht).2),((hc x).word hp he).trans (by omega)⟩
  exact Nat.mul_le_mul_right _ (List.length_finRange.trans_le hd)

end TTOrder.Point
