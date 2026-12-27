module

public import TTOrder.Cost.Recover.Output

/-! Expand the reconstruction charge into individual coordinate
tests, matrix entries, right hand sides, and determinant formulas. -/

@[expose] public section
namespace TTOrder.Recover
open Encoding

variable {I K : Type} [DecidableEq I] [Field K] {n : I → ℕ} {w : List I}
    {J : Finset I} {p : ℕ}

omit [DecidableEq I] in
theorem label_tests (n : I → ℕ) (w : List I) (r : ℕ) :
    (∑ _ : Fin r, (w.map fun i => (List.finRange (n i)).length).sum) =
      r * (w.map n).sum := by simp

def samples (C : Train K n w 1) (F : Frame n) (J : Finset I) (l : Cells n J) :=
  ∑ k, (Point.eval C (joinCells n J (l,F.cols J k))).2

theorem samples_eq (C : Train K n w 1) (F : Frame n) (J : Finset I) (l : Cells n J) :
    samples C F J l = F.r * pointCharge C := by
  simp [samples,Point.eval,point_charge]

theorem layer_charge (C : Train K n w 1) (i : I) (a : Fin p → Cells n J) (F : Frame n) :
    let S := insert i J
    let M := square (F.matrix S (entryFn C)).transpose
    (∑ t, samples C F S (F.rows S t)) +
      (∑ v, ∑ t, let l := addCell i (a t) v
        samples C F S l +
          ∑ k, (quotient M (cache (rhs F S (entryFn C) l)) k).ops) ≤
    layerOps (n i) p F.r (pointCharge C) := by
  intro S M
  have hh (v : Fin (n i)) (t : Fin p) :
      let l := addCell i (a t) v
      samples C F S l + (∑ k, (quotient M (cache (rhs F S (entryFn C) l)) k).ops)
        ≤ F.r * pointCharge C + F.r * quotientOps F.r := by
    intro l
    rw [samples_eq]
    apply Nat.add_le_add_left
    simpa using (Finset.sum_le_sum (s := Finset.univ) (fun k _ =>
      quotient_ops M (cache (rhs F S (entryFn C) l)) k))
  apply Nat.add_le_add
  · simp [samples_eq,mul_assoc]
  simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul,mul_assoc] using
    (Finset.sum_le_sum (s := Finset.univ) (fun v _ =>
      Finset.sum_le_sum (s := Finset.univ) (fun t _ => hh v t)))

theorem last_charge (C : Train K n w 1) (z : Coord n) (i : I) (a : Fin p → Cells n J) :
    (∑ v, ∑ t, (Point.eval C (fill (insert i J) (addCell i (a t) v) z)).2) =
      n i * p * pointCharge C := by
  simp [Point.eval,point_charge,mul_assoc]

end TTOrder.Recover
