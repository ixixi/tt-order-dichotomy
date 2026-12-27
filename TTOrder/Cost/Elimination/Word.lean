module

public import TTOrder.Cost.Elimination.Projection
public import TTOrder.Cost.Height.Cramer

/-! Bounds for every work matrix in the dense elimination scan. -/

@[expose] public section
namespace TTOrder.Elimination

open Encoding Height

variable {X L : Type} [DecidableEq X] [Fintype X]
  {P : Finset (X → ℚ)} {J : Finset X} {W : List (Work ℚ X L)} {D m : ℕ}

def good (D m : ℕ) (v : X → ℚ) := ∀ i, Cleared D m (v i)

def workBits (k m : ℕ) := 4*((k+1)*(k+1) + m*(k+1)) + 11

omit [DecidableEq X] [Fintype X] in
theorem augmented_entries (h : Stage (good D m) P J W) (hs : D ≤ 2^m) (k : X) :
    ∀ i a, Cleared D m (augmented P J k i a) := by
  intro i a
  cases i with
  | none =>
    cases a with
    | none => exact cleared_unit hs
    | some _ => exact Cleared.zero _ _
  | some x =>
    cases a with
    | none => exact h.pivots x x.property k
    | some j => exact h.pivots x x.property j

omit [DecidableEq X] [Fintype X] in
theorem probe_entries (h : Stage (good D m) P J W) {v : Work ℚ X L}
    (hv : v ∈ W) (k : X) : ∀ a, Cleared D m (probe J k v.2.1 a) := by
  rintro (_|a)
  · exact h.originals _ hv k
  exact h.originals _ hv a

omit [DecidableEq X] in
theorem work_word (h : Stage (good D m) P J W) (hd : 0 < D) (hs : D ≤ 2^m)
    {v : Work ℚ X L} (hv : v ∈ W) (k : X) :
    (rationals.put (v.1 k)).length ≤ workBits (Fintype.card X) m := by
  let H := augmented P J k
  obtain ⟨f,hf,hspan,hlin⟩ := row_basis H
  have hx := projection_mem h hv k
  rw [← hspan] at hx
  obtain ⟨c,hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℚ).mp hx
  have he (a) : ∑ i, c i * H (f i) a = probe J k v.2.1 a := by
    have := congrFun hc a
    rwa [Finset.sum_apply] at this
  rcases residual_coordinate h hv k f hf c he with hz|⟨i,hi⟩
  · rw [hz]
    have h0 := (Cleared.zero 1 0).word Nat.zero_lt_one (Nat.le_refl (2^0))
    unfold workBits
    omega
  rw [hi]
  have hr : H.rank ≤ Fintype.card X + 1 := by
    refine H.rank_le_card_width.trans ?_
    rw [Fintype.card_option,Fintype.card_coe]
    exact Nat.add_le_add_right (Finset.card_le_univ J) _
  exact (independent_word hd (H.submatrix f id) (fun i => augmented_entries h hs k (f i))
    hlin _ (probe_entries h hv k) c he i).trans
    (Nat.add_le_add_right (Nat.mul_le_mul_left _
      (Nat.add_le_add (Nat.mul_le_mul hr hr) (Nat.mul_le_mul_left _ hr))) _)

theorem during_word {B : List (Record ℚ X L)} (ha : ∀ x ∈ B, good D m x.1)
    (hd : 0 < D) (hs : D ≤ 2^m) {cols : List X} (t : During cols (B.map start) W)
    {v : Work ℚ X L} (hv : v ∈ W) (k : X) :
    (rationals.put (v.1 k)).length ≤ workBits (Fintype.card X) m := by
  obtain ⟨_,_,h⟩ := t.stage (initial ha)
  exact work_word h hd hs hv k

end TTOrder.Elimination
