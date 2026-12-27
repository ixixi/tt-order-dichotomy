module

public import TTOrder.Cost.Oracle.Scalar

/-! A cut minor can be specified in input order, with k values per
physical axis. On the cut side the values are shared along a row,
and on the other side they are shared along a column. Repeated values
are allowed even when they give repeated rows or columns. -/

@[expose] public section
namespace TTOrder.Fixed

variable {I K : Type} [DecidableEq I] {n : I → ℕ} {k : ℕ}

abbrev Choices (n : I → ℕ) (k : ℕ) := ∀ i, Fin k → Fin (n i)

def pick (S : Finset I) (u : Choices n k) (a b : Fin k) : Coord n :=
  fun i => u i (if i ∈ S then a else b)

def values (T : Tensor K n) (S : Finset I) (u : Choices n k) :
    Matrix (Fin k) (Fin k) K :=
  Matrix.of fun a b => T (pick S u a b)

theorem values_minor (T : Tensor K n) (S : Finset I) (u : Choices n k) :
    values T S u = (flatten T S).submatrix
      (fun a i => u i.val a) (fun b i => u i.val b) := by
  ext a b
  change T (pick S u a b) = T _
  congr 1
  funext i
  by_cases h : i ∈ S <;> simp [pick,h]

/-- The two lists of partial assignments can be assembled locally,
without assuming positive axis dimensions or a nonempty minor. -/
theorem minor_values (T : Tensor K n) (S : Finset I)
    (r : Fin k → Cells n S) (c : Fin k → OtherCells n S) :
    ∃ u : Choices n k, values T S u = (flatten T S).submatrix r c := by
  let u : Choices n k := fun i a => if h : i ∈ S then r a ⟨i,h⟩ else c a ⟨i,h⟩
  refine ⟨u,?_⟩
  ext a b
  change T (pick S u a b) = T _
  congr 1
  funext i
  by_cases h : i ∈ S <;> simp [pick,u,h]

variable [Fintype I] [Field K]

theorem cutRank_iff (T : Tensor K n) (S : Finset I) (k : ℕ) :
    k ≤ cutRank T S ↔ ∃ u : Choices n k, (values T S u).det ≠ 0 := by
  rw [cutRank,Oracle.minor_iff]
  constructor
  · rintro ⟨r,c,hd⟩
    obtain ⟨u,he⟩ := minor_values T S r c
    exact ⟨u,by rw [he]; exact hd⟩
  rintro ⟨u,hu⟩
  rw [values_minor] at hu
  exact ⟨_,_,hu⟩

theorem cutRank_le_iff (T : Tensor K n) (S : Finset I) (b : ℕ) :
    cutRank T S ≤ b ↔ ∀ u : Choices n (b+1), (values T S u).det = 0 := by
  rw [← Nat.not_lt, Nat.lt_iff_add_one_le, cutRank_iff]
  simp only [not_exists,not_not]

theorem fits_iff (T : Tensor K n) (w : List I) (b : ℕ) :
    Fits T b w ↔ w.Nodup ∧ w.toFinset = Finset.univ ∧
      ∀ t, 0 < t → t < w.length → ∀ u : Choices n (b+1),
        (values T (w.take t).toFinset u).det = 0 := by
  simp only [Fits,cutRank_le_iff]

/-- At positive width the endpoints can be tested as well. -/
theorem fits_all_iff (T : Tensor K n) (w : List I) {b : ℕ} (hb : 1 ≤ b) :
    Fits T b w ↔ w.Nodup ∧ w.toFinset = Finset.univ ∧
      ∀ t ≤ w.length, ∀ u : Choices n (b+1), (values T (w.take t).toFinset u).det = 0 := by
  rw [← walk_univ_iff T hb]
  simp [Walk,cutAt,cutRank_le_iff]

end TTOrder.Fixed
