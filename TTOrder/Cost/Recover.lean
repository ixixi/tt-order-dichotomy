module

public import TTOrder.Cost.Recover.Schedule
public import TTOrder.Cost.Point.Size

/-! Concrete reconstruction on a successful order. All computations
use the given cores. The input labels are decoded into actual coordinate
assignments, with one common set of suffixes per new internal bond.
The scalar charge includes the preliminary zero test and every minor
search, but does not measure index handling or bit operations. -/

@[expose] public section
namespace TTOrder.Recover
open Encoding Height

variable {X : Input ℚ} {s : Bits} {v : List (Fin X.d)} {b N : ℕ}

/-- Safety of all reconstruction queries, including the zero test,
of all evaluations of input entries, and of every Cramer calculation
with any of the selected pivots and any proposed row. -/
def Safe (X : Input ℚ) (b N : ℕ) : Prop :=
  (∀ (S : Finset (Fin X.d)) (j : ℕ), j ≤ b →
    SweepWork.TraceSafe S Sᶜ [] j N X.train) ∧
  (∀ x, Point.Safe N x X.train) ∧
  ∀ S (F : Frame X.n), F.r ≤ b → (F.matrix S X.eval).det ≠ 0 →
    ∀ l k, Short N b (coords F S X.eval l k) ∧
      SweepWork.Checked (Short N b)
        (quotient (F.matrix S X.eval).transpose (rhs F S X.eval l) k)

theorem safe (h : Input.decode ratReader s = some X) (hb : 1 ≤ b) :
    Safe X b s.length := by
  obtain ⟨hN,hD,_,hW,_⟩ := Input.read_bounds ratReader h
  obtain ⟨hd,hs,he⟩ := input_tensor h
  refine ⟨fun S j _ => SweepWork.cut_safe S j X.train (List.nodup_finRange _)
    (List.length_finRange.trans_le hN) (fun t ht => (hW t ht).2) (input_bounds h) hD,
    fun x => (Point.on_bits h x).2.2.1,?_⟩
  intro S F hr hm l k
  have hm' : (F.matrix S X.eval).transpose.det ≠ 0 := by rw [Matrix.det_transpose]; exact hm
  have hf (i t) : Cleared (denom (coefficients X.train)) (2*s.length)
      ((F.matrix S X.eval).transpose i t) :=
    he (joinCells X.n S (F.rows S t,F.cols S i))
  have hx (i) : Cleared (denom (coefficients X.train)) (2*s.length) (rhs F S X.eval l i) :=
    he (joinCells X.n S (l,F.cols S i))
  exact quotient_safe hr hb hd hs hf hx hm' k

/-- The actual output train, its exact bonds, the scalar charge,
the encoded length and decoding identity, together with all rational
operand bounds. -/
theorem rational (h : Input.decode ratReader s = some X) (hb : 1 ≤ b)
    (hf : Fits X.eval b v) :
    Output ratReader X v b s.length (coreBits s.length b) ∧ Safe X b s.length := by
  have ht := safe h hb
  obtain ⟨hd,hs,he⟩ := input_tensor h
  refine ⟨on_bits ratReader h hb hf ?_ (fun S F hr hm l k => (ht.2.2 S F hr hm l k).1),ht⟩
  intro x
  have hD : denom (coefficients X.train) ≤ 2^(2*s.length) :=
    hs.trans (Nat.pow_le_pow_right (by decide) (by omega))
  exact short ⟨hd,hD,he x⟩ ((Nat.le_mul_of_pos_right _ hb).trans (Nat.le_add_left _ _))

end TTOrder.Recover
