module

public import TTOrder.Minors

/-! The input representation to the matrix rank subroutine. -/

@[expose] public section
namespace TTOrder.RawBasis

def matrix {K : Type} [Zero K] (A : List (List K)) (n : ℕ) : Matrix (Fin A.length) (Fin n) K :=
  Matrix.of fun i j => (A.getD i.val []).getD j.val 0

end TTOrder.RawBasis
