module

public import CslibFrontier.Computability.Complexity.Reduction
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Nat.Bits
public import Mathlib.LinearAlgebra.Matrix.Rank
import TTOrderMachine.Dichotomy

/-! # Fixed-width ordering of explicitly encoded tensor trains

The input is a bit string. Its cores occur in axis order 0, …, d − 1.
The order tested for small prefix ranks can be any permutation of these axes.
The width bound is fixed for each language and places no upper bound on
the dimensions or on the bonds of the input train.
-/

@[expose] public section
namespace TTOrderReview
open Cslib.Encoding Cslib.Complexity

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

/-! Relate the independent bit-string definition above to the decoder
and the ordering problem used by the machine proofs. -/
namespace Bridge

variable {w : List (Fin d)} {p : ℕ}

private def train : {w : List (Fin d)} → {p : ℕ} → Chain K n w p → TTOrder.Train K n w p
  | _, _, .nil => .nil
  | _, _, .cons G tail => .cons G (train tail)

private theorem onto (T : TTOrder.Train K n w p) : ∃ C : Chain K n w p, train C = T := by
  induction T with
  | nil => exact ⟨.nil, rfl⟩
  | cons G _ ih =>
    obtain ⟨tail, rfl⟩ := ih
    exact ⟨.cons G tail, rfl⟩

private theorem widths_eq (C : Chain K n w p) :
    TTOrder.Encoding.rights (train C) = C.widths := by
  induction C with
  | nil => rfl
  | cons G tail ih => simp only [train, TTOrder.Encoding.rights, Chain.widths, ih]

private theorem scalars_eq (C : Chain K n w p) :
    TTOrder.Encoding.coefficients (train C) = C.scalars := by
  induction C with
  | nil => rfl
  | cons G tail ih =>
    simp only [train, TTOrder.Encoding.coefficients, Chain.scalars, ih]
    rfl

private theorem write_eq (c : TTOrder.Encoding.Code K) (C : Chain K n (List.finRange d) 1) :
    TTOrder.Encoding.encode c (train C) = write c.put C := by
  simp only [TTOrder.Encoding.encode, TTOrder.Encoding.header, widths_eq, scalars_eq,
    List.length_finRange, write, List.ofFn_eq_map]
  rfl

private theorem positive_iff (C : Chain K n (List.finRange d) 1) :
    (∀ q ∈ C.widths, 0 < q) ↔ ∀ t ≤ d, 0 < (train C).bond t := by
  rw [← widths_eq C]
  constructor
  · intro h t ht
    cases t with
    | zero => simp [TTOrder.Train.bond]
    | succ t =>
      have ht' : t < (List.finRange d).length := by simpa using ht
      exact h _ (List.mem_iff_getElem?.mpr ⟨t, TTOrder.Encoding.rights_get _ ht'⟩)
  · intro h q hq
    obtain ⟨t, ht⟩ := List.mem_iff_getElem?.mp hq
    obtain ⟨ht', -⟩ := List.getElem?_eq_some_iff.mp ht
    rw [TTOrder.Encoding.rights_length] at ht'
    rw [TTOrder.Encoding.rights_get _ ht'] at ht
    rw [← Option.some.inj ht]
    exact h _ (by simpa using ht')

variable [Field K]

private theorem product_eq (C : Chain K n w p) (x : (i : Fin d) → Fin (n i)) :
    (train C).run x = C.product x := by
  induction C with
  | nil => rfl
  | cons G tail ih => simp only [train, TTOrder.Train.run, Chain.product, ih]

private theorem cut_eq (C : Chain K n (List.finRange d) 1) (S : Finset (Fin d)) :
    TTOrder.flatten (train C).eval S = cut C S := by
  ext x y
  simp only [TTOrder.flatten, TTOrder.Train.eval, cut, Matrix.of_apply, product_eq]

private theorem orderable_iff (C : Chain K n (List.finRange d) 1) (b : ℕ) :
    orderable b C ↔ TTOrder.HasOrder (train C).eval b := by
  constructor
  · rintro ⟨v, h, hr⟩
    refine ⟨v, h.nodup_iff.mpr (List.nodup_finRange _), ?_, ?_⟩
    · ext i
      exact List.mem_toFinset.trans (h.mem_iff.trans
        (iff_of_true (List.mem_finRange i) (Finset.mem_univ i)))
    · intro t ht ht'
      rw [TTOrder.cutRank, cut_eq]
      rw [h.length_eq, List.length_finRange] at ht'
      exact hr _ ht ht'
  · rintro ⟨v, hd, hv, hr⟩
    have h : v.Perm (List.finRange d) := by
      apply (List.perm_ext_iff_of_nodup hd (List.nodup_finRange d)).mpr
      intro i
      rw [← List.mem_toFinset, hv]
      exact iff_of_true (Finset.mem_univ i) (List.mem_finRange i)
    refine ⟨v, h, ?_⟩
    intro t ht ht'
    rw [← cut_eq]
    exact hr _ ht (by rwa [h.length_eq, List.length_finRange])

private theorem language_eq {c : TTOrder.Encoding.Code K} (r : TTOrder.Encoding.Reader c)
    (b : ℕ) : language c.put b = TTOrder.language r b := by
  ext s
  change _ ↔ TTOrder.Encoding.Accepts r b s
  constructor
  · rintro ⟨d, n, C, hd, hn, hp, hs, h⟩
    let X : TTOrder.Encoding.Input K := ⟨d, n, train C, hd, hn, (positive_iff C).mp hp⟩
    refine ⟨X, (TTOrder.Encoding.Input.decode_iff r).mpr ?_, (orderable_iff C b).mp h⟩
    exact hs.trans (write_eq c C).symm
  · rintro ⟨X, hs, h⟩
    obtain ⟨C, hc⟩ := onto X.train
    refine ⟨X.d, X.n, C, X.nonempty, X.positive, (positive_iff C).mpr ?_, ?_,
      (orderable_iff C b).mpr ?_⟩
    · rw [hc]
      exact X.bonds
    · rw [← write_eq c C, hc]
      exact (TTOrder.Encoding.Input.decode_iff r).mp hs
    · rw [hc]
      exact h

private theorem classify {c : TTOrder.Encoding.Code K} (r : TTOrder.Encoding.Reader c)
    {b : ℕ} (h : TTOrder.Classified r b) :
    language c.put b ∈ NP encBits ∧
    (b ≤ 4 → language c.put b ∈ P encBits) ∧
    (5 ≤ b → NPComplete encBits (language c.put b)) := by
  rw [language_eq r b]
  exact ⟨h.1, fun hb => (h.2.1 hb).1, h.2.2⟩

end Bridge

/-- For a finite field the code is fixed, nonempty on each symbol, and
prefix-free: a coefficient word followed by arbitrary bits uniquely
determines both the coefficient and the remaining bits. -/
theorem fixed_width_dichotomy (b : ℕ) (hb : 1 ≤ b) :
    (language rational b ∈ NP encBits ∧
      (b ≤ 4 → language rational b ∈ P encBits) ∧
      (5 ≤ b → NPComplete encBits (language rational b))) ∧
    (∀ (F : Type) [Field F] [Finite F] (code : F → List Bool),
      (∀ a, 0 < (code a).length) →
      Function.Injective (fun p : F × List Bool => code p.1 ++ p.2) →
      language code b ∈ NP encBits ∧
      (b ≤ 4 → language code b ∈ P encBits) ∧
      (5 ≤ b → NPComplete encBits (language code b))) := by
  obtain ⟨hq, hf, _⟩ := TTOrder.fixed_width_dichotomy b hb
  refine ⟨Bridge.classify _ hq, ?_⟩
  intro F _ _ code hp hi
  let join := fun p : F × List Bool => code p.1 ++ p.2
  have hcode : Function.Injective code := by
    intro a a' h
    have he : join (a, []) = join (a', []) := by simp only [join, h]
    exact congrArg Prod.fst (hi he)
  let c : TTOrder.Encoding.Code F := ⟨code, hcode, hp⟩
  let r : TTOrder.Encoding.Reader c :=
    ⟨fun s => some (Function.invFun join s),
     fun a s => congrArg some (Function.leftInverse_invFun hi (a, s))⟩
  exact Bridge.classify r (hf r)

end TTOrderReview
