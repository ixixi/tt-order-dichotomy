module

public import TTOrder.Minors
public import Mathlib.Algebra.Polynomial.Roots

/-! Moving all grid points along the same scalar parameter suffices.
One endpoint certifies the pivots and the other certifies the full rank. -/

@[expose] public section
namespace TTOrder.Grid

open Polynomial

variable {K m p : Type} [Field K] {k : ℕ}

private theorem minor_polynomial (M : K → Matrix m p K)
    (hM : ∀ i j, ∃ q : K[X], ∀ t, q.eval t = M t i j)
    (a : Fin k → m) (b : Fin k → p) :
    ∃ q : K[X], ∀ t, q.eval t = ((M t).submatrix a b).det := by
  choose f hf using hM
  let P := (Matrix.of f).submatrix a b
  refine ⟨P.det, fun t => ?_⟩
  change evalRingHom t P.det = _
  rw [RingHom.map_det, RingHom.mapMatrix_apply]
  congr 1
  ext i j
  exact hf _ _ _

variable {U V : Type} [Fintype U] [Fintype V]

/-- Simultaneous nonvanishing over the evaluation field. Each grid point
uses the same pivot indices. The final matrix may use arbitrary row and
column selections, provided its entries are polynomial in the parameter. -/
theorem interpolate [Infinite K] (F : K → U → V → Matrix m p K)
    (hF : ∀ x y i j, ∃ q : K[X], ∀ t, q.eval t = F t x y i j)
    {a : Fin k → m} {b : Fin k → p}
    (hd : ∀ x y, ((F 0 x y).submatrix a b).det ≠ 0)
    (M : K → Matrix U V K)
    (hM : ∀ i j, ∃ q : K[X], ∀ t, q.eval t = M t i j) :
    ∃ t, (∀ x y, ((F t x y).submatrix a b).det ≠ 0) ∧ (M 1).rank ≤ (M t).rank := by
  obtain ⟨r,c,hm⟩ := rank_minor (M 1)
  obtain ⟨q,hq⟩ := minor_polynomial M hM r c
  choose w hw using fun x y => minor_polynomial (fun t => F t x y) (hF x y) a b
  have hn : q * (∏ x, ∏ y, w x y) ≠ 0 := by
    apply mul_ne_zero
    · intro h
      apply hm
      rw [← hq, h, eval_zero]
    · refine Finset.prod_ne_zero_iff.mpr fun x _ => Finset.prod_ne_zero_iff.mpr fun y _ => ?_
      intro h
      apply hd x y
      rw [← hw x y, h, eval_zero]
  obtain ⟨t,ht⟩ : ∃ t : K, (q * (∏ x, ∏ y, w x y)).eval t ≠ 0 := by
    by_contra! h
    exact hn (Polynomial.funext fun t => (h t).trans eval_zero.symm)
  rw [eval_mul, mul_ne_zero_iff, hq, eval_prod] at ht
  refine ⟨t, fun x y => ?_, ?_⟩
  · have h := Finset.prod_ne_zero_iff.mp ht.2 x (Finset.mem_univ x)
    rw [eval_prod] at h
    rw [← hw x y]
    exact Finset.prod_ne_zero_iff.mp h y (Finset.mem_univ y)
  · have h := (M t).rank_submatrix_le r c
    rw [Matrix.rank_of_det_ne_zero ht.1, Fintype.card_fin] at h
    exact h

end TTOrder.Grid
