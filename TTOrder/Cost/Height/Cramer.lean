module

public import TTOrder.Cost.Height.Input

/-! Ratios of two minors with the same denominator have short rational
codes. This controls the coordinates of a row in any basis of actual
rows of a flattening, regardless of its number of columns. -/

@[expose] public section
namespace TTOrder.Height

open Encoding Matrix
variable {D m r : ℕ}

theorem ratio_word {x y : ℚ} (hx : Cleared D m x) (hy : Cleared D m y)
    (hD : 0 < D) (hy0 : y ≠ 0) :
    (rationals.put (x/y)).length ≤ 4*m + 11 := by
  obtain ⟨u,hu,hu'⟩ := hx
  obtain ⟨v,hv,hv'⟩ := hy
  have hd := Nat.cast_ne_zero (R := ℚ) |>.mpr hD.ne'
  have hn : v ≠ 0 := by
    intro h
    exact mul_ne_zero hd hy0 (by rw [← hv,h,Int.cast_zero])
  have he : x / y = Rat.divInt u v := by
    rw [Rat.divInt_eq_div,hu,hv,mul_div_mul_left _ _ hd]
  have ha : (x/y).num.natAbs ≤ 2^m := by
    rw [he]
    by_cases h : u = 0
    · simp [h]
    exact (Int.natAbs_le_of_dvd_ne_zero (Rat.num_dvd u hn) h).trans hu'
  have hb : (x/y).den ≤ 2^m := by
    rw [he]
    simpa using (Int.natAbs_le_of_dvd_ne_zero (Rat.den_dvd u v) hn).trans hv'
  rw [rational_length]
  have := bits_succ_le ha
  have := bits_succ_le hb
  omega

/-- A common bound for the Cramer coordinates of any solution. -/
theorem solution_word {M : Matrix (Fin r) (Fin r) ℚ} {x c : Fin r → ℚ}
    (hd : 0 < D) (hM : ∀ i k, Cleared D m (M i k))
    (hx : ∀ i, Cleared D m (x i)) (h : M.det ≠ 0) (hc : M.mulVec c = x) (a : Fin r) :
    (rationals.put (c a)).length ≤ 4*(r*r + m*r) + 11 := by
  have hu : ∀ i k, Cleared D m (M.updateCol a x i k) := by
    intro i k
    rw [updateCol_apply]
    split
    · exact hx i
    exact hM i k
  have he : c a = (M.updateCol a x).det / M.det := by
    rw [← Matrix.cramer_apply,Matrix.cramer_eq_adjugate_mulVec,← hc,Matrix.mulVec_mulVec,
      Matrix.adjugate_mul, Matrix.smul_mulVec,Matrix.one_mulVec,Pi.smul_apply,smul_eq_mul,
      mul_div_cancel_left₀ _ h]
  rw [he]
  exact ratio_word (Cleared.det hu) (Cleared.det hM) (Nat.pow_pos hd) h

/-- Coordinates in an independent family of rows. A square pivot
can be chosen once for every right hand side. -/
theorem independent_word {J : Type} [Fintype J] (hd : 0 < D)
    (A : Matrix (Fin r) J ℚ) (hA : ∀ i k, Cleared D m (A i k))
    (hi : LinearIndependent ℚ A.row) (y : J → ℚ) (hy : ∀ k, Cleared D m (y k))
    (c : Fin r → ℚ) (hc : ∀ k, ∑ i, c i * A i k = y k) (a : Fin r) :
    (rationals.put (c a)).length ≤ 4*(r*r + m*r) + 11 := by
  have hr : A.transpose.rank = r := by
    rw [rank_transpose,hi.rank_matrix,Fintype.card_fin]
  obtain ⟨g,_,_,hg⟩ := row_basis A.transpose
  let e := finCongr hr.symm
  let M := A.transpose.submatrix (g ∘ e) id
  have hm : LinearIndependent ℚ M.row := hg.comp e e.injective
  have he := ((isUnit_iff_isUnit_det _).mp (linearIndependent_row_iff_isUnit.mp hm)).ne_zero
  apply solution_word (M := M) hd (fun i k => hA k (g (e i))) (fun i => hy (g (e i))) he _ a
  funext i
  rw [mulVec_apply,dotProduct]
  simp only [M,row,submatrix_apply,transpose_apply,Function.comp_apply,id_eq]
  simpa only [mul_comm] using hc (g (e i))

variable {I : Type} [DecidableEq I] [Fintype I] {n : I → ℕ} {S : Finset I}

omit [Fintype I] in
theorem filled (S : Finset I) (a b : Cells n S) (x : OtherCells n S) :
    fill S a (joinCells n S (b,x)) = joinCells n S (a,x) := by
  funext i
  by_cases h : i ∈ S <;> simp [fill,joinCells,h]

theorem expansion_word (hd : 0 < D) {T : Tensor ℚ n} (hT : ∀ x, Cleared D m (T x))
    (a : Fin r → Cells n S) (hi : LinearIndependent ℚ ((flatten T S).row ∘ a))
    (l : Cells n S) (c : Fin r → ℚ)
    (hc : ∀ x, ∑ j, c j * T (fill S (a j) x) = T (fill S l x)) (k : Fin r) :
    (rationals.put (c k)).length ≤ 4*(r*r + m*r) + 11 := by
  let A := (flatten T S).submatrix a id
  refine independent_word hd A (fun i b => hT (joinCells n S (a i,b))) hi
    (fun y => T (joinCells n S (l,y))) (fun _ => hT _) c ?_ k
  intro y
  have h := hc (joinCells n S (l,y))
  simp only [filled] at h
  exact h

end TTOrder.Height
