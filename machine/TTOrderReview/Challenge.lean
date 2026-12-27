module

public import Cslib.Computability.Encoding.Basic
public import Cslib.Computability.Machines.Turing.MultiTape.Deterministic
public import Cslib.Foundations.Data.Nat.PolynomialBound
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Nat.Bits
public import Mathlib.LinearAlgebra.Matrix.Rank

/-! # Fixed-width ordering of explicitly encoded tensor trains

The input is a bit string. Its cores occur in axis order 0, …, d − 1.
The order tested for small prefix ranks can be any permutation of these axes.
The width bound is fixed for each language and places no upper bound on
the dimensions or on the bonds of the input train.
-/

@[expose] public section
namespace TTOrderReview
open Cslib.Encoding

/-- A deterministic binary multitape Turing machine computes the encoded output.
Both time and work space are polynomially bounded in the input bit length. -/
def polyMap {α β : Type} (src : α ↪ List Bool) (dst : β ↪ List Bool) (f : α → β) : Prop :=
  ∃ time space : ℕ → ℕ, Cslib.PolynomiallyBounded time ∧ Cslib.PolynomiallyBounded space ∧
    Turing.MultiTapeTM.ComputableInTimeAndSpaceOfLength f src dst time space

/-- A polynomial-time decider on bit strings. -/
def inP (L : Set (List Bool)) : Prop :=
  ∃ accept : List Bool → Bool, polyMap encBits encBool accept ∧
    ∀ x, x ∈ L ↔ accept x = true

/-- A polynomial-time verifier on encoded instances and binary witnesses.
Padding allows the witness length to equal a fixed polynomial in the instance length. -/
def inNP {α : Type} (code : α ↪ List Bool) (L : Set α) : Prop :=
  ∃ (size : Polynomial ℕ) (check : α × List Bool → Bool),
    polyMap (encProd code encBits) encBool check ∧
    ∀ x, x ∈ L ↔ ∃ w : List Bool, w.length = size.eval (code x).length ∧ check (x, w) = true

/-- NP membership and polynomial-time many-one reductions from every encoded NP problem. -/
def completeNP (L : Set (List Bool)) : Prop :=
  inNP encBits L ∧ ∀ (α : Type) (code : α ↪ List Bool) (A : Set α), inNP code A →
    ∃ reduce : α → List Bool, polyMap code encBits reduce ∧ ∀ x, x ∈ A ↔ reduce x ∈ L

variable {K : Type} {d : ℕ} {n : Fin d → ℕ}

/-- A chain on a list of axes, indexed by its left bond. The empty
tail forces the right boundary to be one. A core on axis i consists
of one p by q matrix for each physical index on i. -/
inductive Chain (K : Type) {d : ℕ} (n : Fin d → ℕ) : List (Fin d) → ℕ → Type where
  | nil : Chain K n [] 1
  | cons {i : Fin d} {w : List (Fin d)} {p q : ℕ}
      (G : Fin (n i) → Matrix (Fin p) (Fin q) K)
      (tail : Chain K n w q) : Chain K n (i :: w) p

/-- Right bond of each successive core, including the final one. -/
def Chain.widths : {w : List (Fin d)} → {p : ℕ} → Chain K n w p → List ℕ
  | _, _, .nil => []
  | _, _, .cons (q := q) _ tail => q :: tail.widths

/-- At a full coordinate, multiply the selected slices from left to right. -/
def Chain.product [Field K] (x : (i : Fin d) → Fin (n i)) :
    {w : List (Fin d)} → {p : ℕ} → Chain K n w p → Matrix (Fin p) (Fin 1) K
  | _, _, .nil => 1
  | _, _, .cons (i := i) G tail => G (x i) * tail.product x

/-- Row and column indices are partial tuples on complementary sets of axes. -/
def cut [Field K] (C : Chain K n (List.finRange d) 1) (S : Finset (Fin d)) :
    Matrix ((i : {i // i ∈ S}) → Fin (n i)) ((i : {i // i ∉ S}) → Fin (n i)) K :=
  Matrix.of fun x y =>
    C.product (fun i => if h : i ∈ S then x ⟨i, h⟩ else y ⟨i, h⟩) 0 0

/-- All nonempty proper prefixes in one common permutation must pass. -/
def orderable [Field K] (b : ℕ) (C : Chain K n (List.finRange d) 1) : Prop :=
  ∃ order : List (Fin d), order.Perm (List.finRange d) ∧
    ∀ t : ℕ, 0 < t → t < d → (cut C (order.take t).toFinset).rank ≤ b

/-- Write m+1 in binary, low bit first, prefixed by its bit length
in unary and a zero delimiter. -/
def natural (m : ℕ) : List Bool :=
  let w := (m + 1).bits
  List.replicate w.length true ++ false :: w

/-- Sign bit, absolute numerator, positive denominator in lowest terms. -/
def rational (a : ℚ) : List Bool :=
  decide (a.num < 0) :: (natural a.num.natAbs ++ natural a.den)

/-- Within a core the fastest index is the column, then the row,
then the physical coordinate. -/
def entries {m p q : ℕ} (G : Fin m → Matrix (Fin p) (Fin q) K) : List K :=
  List.ofFn fun k : Fin (m * p * q) =>
    let ij := finProdFinEquiv.symm k
    let xi := finProdFinEquiv.symm ij.1
    G xi.1 xi.2 ij.2

def Chain.scalars : {w : List (Fin d)} → {p : ℕ} → Chain K n w p → List K
  | _, _, .nil => []
  | _, _, .cons G tail => entries G ++ tail.scalars

/-- Axis count, physical dimensions, internal bond dimensions, then
all the coefficients of all the cores in the supplied order. -/
def write (code : K → List Bool) (C : Chain K n (List.finRange d) 1) : List Bool :=
  natural d ++ (List.ofFn n).flatMap natural ++ C.widths.dropLast.flatMap natural ++
    C.scalars.flatMap code

/-- Only exact encodings of positive shapes and positive bonds can be accepted.
The two boundary bonds are one. Malformed strings are outside the language. -/
def language [Field K] (code : K → List Bool) (b : ℕ) : Set (List Bool) :=
  {s | ∃ (d : ℕ) (n : Fin d → ℕ) (C : Chain K n (List.finRange d) 1),
    0 < d ∧ (∀ i, 0 < n i) ∧ (∀ q ∈ C.widths, 0 < q) ∧
    s = write code C ∧ orderable b C}

/-- For a finite field the code is fixed, nonempty on each symbol, and
prefix-free: a coefficient word followed by arbitrary bits uniquely
determines both the coefficient and the remaining bits. -/
theorem fixed_width_dichotomy (b : ℕ) (hb : 1 ≤ b) :
    (inNP encBits (language rational b) ∧
      (b ≤ 4 → inP (language rational b)) ∧
      (5 ≤ b → completeNP (language rational b))) ∧
    (∀ (F : Type) [Field F] [Finite F] (code : F → List Bool),
      (∀ a, 0 < (code a).length) →
      Function.Injective (fun p : F × List Bool => code p.1 ++ p.2) →
      inNP encBits (language code b) ∧
      (b ≤ 4 → inP (language code b)) ∧
      (5 ≤ b → completeNP (language code b))) := by
  sorry

end TTOrderReview
