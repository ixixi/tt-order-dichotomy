module

public import TTOrder.Cost.Recover.Coordinates

/-! A bounded family of Cramer calculations. Each branch has a fixed
matrix size. Rows and right-hand sides are zero-padded. A size above
the bound or a missing output coordinate returns zero. -/

@[expose] public section
namespace TTOrder.FlatSolve

variable {K : Type} [Field K] {b r : ℕ}

def coordinates (r : ℕ) (M : List (List K)) (x : List K) : List K :=
  List.ofFn fun a : Fin r =>
    (Recover.quotient (Matrix.of fun i l : Fin r => (M.getD i.val []).getD l.val 0)
      (fun i : Fin r => x.getD i.val 0) a).eval

def solve : ℕ → ℕ → List (List K) → List K → ℕ → K
  | 0,_,_,_,_ => 0
  | b+1,r,M,x,k => if decide (r = b+1) then (coordinates (b+1) M x).getD k 0
    else solve b r M x k

theorem solve_eq (hb : r ≤ b) (M : List (List K)) (x : List K) (a : Fin r) :
    solve b r M x a.val = (Recover.quotient
      (Matrix.of fun i l : Fin r => (M.getD i.val []).getD l.val 0)
      (fun i : Fin r => x.getD i.val 0) a).eval := by
  induction b with
  | zero => have := a.isLt; omega
  | succ b ih =>
    rw [solve]
    by_cases h : r = b+1
    · subst r
      simp only [decide_true,ite_true,coordinates,List.getD_eq_getElem?_getD,
        List.getElem?_ofFn,dite_eq_left a.isLt]
      rfl
    · rw [decide_eq_false h,ite_eq_right Bool.false_ne_true]
      exact ih (by omega)

theorem solve_outside (M : List (List K)) (x : List K) (k : ℕ) (h : b < r ∨ r ≤ k) :
    solve b r M x k = 0 := by
  induction b with
  | zero => rfl
  | succ b ih =>
    rw [solve]
    split
    · rename_i he
      have := of_decide_eq_true he
      rw [List.getD_eq_getElem?_getD,List.getElem?_eq_none (by rw [coordinates,List.length_ofFn]; omega)]
      rfl
    · exact ih (by omega)

end TTOrder.FlatSolve
