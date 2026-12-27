module

public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Finset.Card

/-! Coordinate-level interface for TT order finding.
This layer has no assumption about an efficient input representation. -/

@[expose] public section
namespace TTOrder

variable {I : Type} {K : Type} {n : I → ℕ}

/-- A coordinate on every physical axis. -/
abbrev Coord (n : I → ℕ) := (i : I) → Fin (n i)

/-- The semantic tensor, separate from any input encoding. -/
abbrev Tensor (K : Type) (n : I → ℕ) := Coord n → K

variable [Fintype I] [DecidableEq I] [Field K]

/-- The matrix with complementary partial assignments as row and column labels. -/
def flatten (T : Tensor K n) (S : Finset I) :
    Matrix ((i : {i // i ∈ S}) → Fin (n i)) ((i : {i // i ∉ S}) → Fin (n i)) K :=
  Matrix.of fun x y => T (fun i => if h : i ∈ S then x ⟨i, h⟩ else y ⟨i, h⟩)

/-- Exact matrix rank of the cut S. -/
noncomputable def cutRank (T : Tensor K n) (S : Finset I) : ℕ := (flatten T S).rank

/-- All axes are read once. Only nonempty proper prefixes count. -/
def Fits (T : Tensor K n) (b : ℕ) (xs : List I) : Prop :=
  xs.Nodup ∧ xs.toFinset = Finset.univ ∧
    ∀ j : ℕ, 0 < j → j < xs.length → cutRank T (xs.take j).toFinset ≤ b

/-- Existence in the semantic sense. This carries no running-time guarantee. -/
def HasOrder (T : Tensor K n) (b : ℕ) : Prop := ∃ xs, Fits T b xs

theorem hasOrder_mono {T : Tensor K n} {a b : ℕ} (ha : HasOrder T a) (hab : a ≤ b) :
    HasOrder T b := by
  obtain ⟨xs, h₁, h₂, h₃⟩ := ha
  exact ⟨xs, h₁, h₂, fun j hj hlen => le_trans (h₃ j hj hlen) hab⟩

end TTOrder
