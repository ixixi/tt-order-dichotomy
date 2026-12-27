module

public import TTOrder.Upper.Deletion

/-! Two low-rank cuts in a four-index array. A pivot is specified by one
value of each outside index. These values will be product evaluations.
We use a subspace plus a single line in place of explicit quotient spaces. -/

@[expose] public section
namespace TTOrder.Crossing

open Submodule Module Matrix

variable {K A B C D : Type} [Field K]

abbrev Quad (K A B C D : Type) := A → B → C → D → K

def turn (E : Quad K A B C D) : Quad K C B A D := fun c b a => E a b c

def front (E : Quad K A B C D) : Matrix (A × B) (C × D) K :=
  Matrix.of fun x y => E x.1 x.2 y.1 y.2

def band (E : Quad K A B C D) (a : A) : Matrix B (C × D) K :=
  Matrix.of fun b y => E a b y.1 y.2

def wing (E : Quad K A B C D) (a : A) : Matrix (C × B) D K :=
  Matrix.of fun x => E a x.2 x.1

def corner (E : Quad K A B C D) (a : A) (c : C) : Matrix B D K :=
  Matrix.of fun b => E a b c

def outside (E : Quad K A B C D) : Matrix (A × B × C) D K :=
  Matrix.of fun x => E x.1 x.2.1 x.2.2

def inside (E : Quad K A B C D) : Matrix B (A × C × D) K :=
  Matrix.of fun b x => E x.1 b x.2.1 x.2.2

abbrev rows {m n : Type} (M : Matrix m n K) := span K (Set.range M.row)

variable [Fintype A] [Fintype B] [Fintype C] [Fintype D]
  {E : Quad K A B C D} {a : A} {c : C} {k : ℕ}

omit [Fintype A] [Fintype B] in
theorem corner_le_band (E : Quad K A B C D) (a : A) (c : C) :
    (corner E a c).rank ≤ (band E a).rank :=
  (band E a).rank_submatrix_le id (fun d => (c,d))

omit [Fintype A] [Fintype B] [Fintype C] in
theorem corner_le_wing (E : Quad K A B C D) (a : A) (c : C) :
    (corner E a c).rank ≤ (wing E a).rank :=
  (wing E a).rank_submatrix_le (fun b => (c,b)) id

omit [Fintype B] [Fintype C] in
theorem wing_le_front (E : Quad K A B C D) (a : A) :
    (wing E a).rank ≤ (front (turn E)).rank :=
  (front (turn E)).rank_submatrix_le id (fun d => (a,d))

omit [Fintype A] [Fintype B] in
theorem band_le_front (E : Quad K A B C D) (a : A) :
    (band E a).rank ≤ (front E).rank :=
  (front E).rank_submatrix_le (fun b => (a,b)) id

omit [Fintype A] [Fintype B] [Fintype C] [Fintype D] in
theorem band_sub (E : Quad K A B C D) (a : A) : rows (band E a) ≤ rows (front E) :=
  span_mono (by rintro _ ⟨b,rfl⟩; exact ⟨(a,b),rfl⟩)

omit [Fintype A] [Fintype B] [Fintype C] [Fintype D] in
theorem band_eval {U : Submodule K (D → K)} (h : ∀ b c, E a b c ∈ U)
    {f : C × D → K} (hf : f ∈ rows (band E a)) (y : C) : (fun d => f (y,d)) ∈ U := by
  suffices rows (band E a) ≤ U.comap (LinearMap.funLeft K K (fun d => (y,d))) from this hf
  apply span_le.mpr
  rintro _ ⟨b,rfl⟩
  exact h b y

/-- Every D-vector is already visible at a if that slice sees the front rank. -/
theorem outside_le_wing (h : (front E).rank ≤ (band E a).rank) :
    (outside E).rank ≤ (wing E a).rank := by
  have he := eq_of_le_of_finrank_le (band_sub E a)
    (by simpa only [rows, finrank_span_range_row] using h)
  rw [← finrank_span_range_row, ← finrank_span_range_row]
  apply finrank_mono
  apply span_le.mpr
  rintro _ ⟨⟨x,b,y⟩,rfl⟩
  have hm : (front E).row (x,b) ∈ rows (band E a) := by
    rw [he]
    exact subset_span ⟨_,rfl⟩
  exact band_eval (U := rows (wing E a)) (fun b c => subset_span ⟨(c,b),rfl⟩) hm y

omit [Fintype A] [Fintype D] in
/-- The dual equality case uses columns of the opposite cut. -/
theorem inside_le_band (h : (front (turn E)).rank ≤ (wing E a).rank) :
    (inside E).rank ≤ (band E a).rank := by
  have hs : span K (Set.range (wing E a).col) ≤ span K (Set.range (front (turn E)).col) :=
    span_mono (by rintro _ ⟨d,rfl⟩; exact ⟨(a,d),rfl⟩)
  have he := eq_of_le_of_finrank_le hs (by simpa only [finrank_span_range_col] using h)
  rw [← finrank_span_range_col, ← finrank_span_range_col]
  apply finrank_mono
  apply span_le.mpr
  rintro _ ⟨⟨x,y,d⟩,rfl⟩
  let U := span K (Set.range (band E a).col)
  have hm : (front (turn E)).col (x,d) ∈ span K (Set.range (wing E a).col) := by
    rw [he]
    exact subset_span ⟨_,rfl⟩
  suffices span K (Set.range (wing E a).col) ≤
      U.comap (LinearMap.funLeft K K (fun b => (y,b))) from this hm
  apply span_le.mpr
  rintro _ ⟨d',rfl⟩
  exact show (band E a).col (y,d') ∈ U from subset_span ⟨_,rfl⟩

omit [Fintype A] [Fintype B] [Fintype C] [Fintype D] in
theorem outside_turn (E : Quad K A B C D) :
    (outside (turn E)).rank = (outside E).rank := by
  let e : C × B × A ≃ A × B × C :=
    ⟨fun x => (x.2.2,x.2.1,x.1),fun x => (x.2.2,x.2.1,x.1),fun _ => rfl,fun _ => rfl⟩
  exact (outside E).rank_submatrix e (Equiv.refl D)

omit [Fintype A] [Fintype B] [Fintype C] [Fintype D] in
theorem inside_turn (E : Quad K A B C D) :
    (inside (turn E)).rank = (inside E).rank := by
  let e : C × A × D ≃ A × C × D :=
    ⟨fun x => (x.2.1,x.1,x.2.2),fun x => (x.2.1,x.1,x.2.2),fun _ => rfl,fun _ => rfl⟩
  exact (inside E).rank_submatrix (Equiv.refl B) e

end TTOrder.Crossing
