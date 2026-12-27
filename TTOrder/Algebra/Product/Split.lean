module

public import TTOrder.Algebra.Product.Lift

/-! A proper opening above the pivot rank produces a nonzero Schur
residual. A coordinate choice on each half of the block suffices. -/

@[expose] public section
namespace TTOrder.Product.Pivot

open Matrix

variable {I K : Type} [Fintype I] [DecidableEq I] [Field K] {n : I → ℕ}
  {T : Tensor K n} {C D B S : Finset I} {k : ℕ} (p : Pivot T C D k)

theorem residual_coordinates (hc : cutRank T C ≤ k) (hd : cutRank T D ≤ k)
    (hb : Tight T C D k B) (hr : k < cutRank T (C ∪ (B ∩ S))) :
    ∃ (x : Cells n (B ∩ S)) (y : Cells n (B \ (B ∩ S))),
      let z := weight (B ∩ S) x p.base
      let w := weight (B \ (B ∩ S)) y p.base
      p.factor B (splice S z w) - p.factor B (splice S z p.base) *
        p.factor B (splice S p.base w) ≠ 0 := by
  by_contra hn
  let Q := B ∩ S
  let z (x : Cells n Q) := weight Q x p.base
  let w (y : Cells n (B \ Q)) := weight (B \ Q) y p.base
  let L := Matrix.of fun (x : Cells n Q × Fin k) =>
    p.factor B (splice S (z x.1) p.base) x.2
  let R := Matrix.of fun i (y : Cells n (B \ Q) × Fin k) =>
    p.factor B (splice S p.base (w y.1)) i y.2
  have he : p.opening B Q = L * R := by
    ext x y
    have e : p.entry B Q x.1 y.1 = p.factor B (splice S (z x.1) (w y.1)) := by
      rw [p.entry_splice Finset.inter_subset_left]
      apply p.congr_factor
      intro i hi
      simp [Q,splice,hi,z,w]
    have h : p.factor B (splice S (z x.1) (w y.1)) =
        p.factor B (splice S (z x.1) p.base) * p.factor B (splice S p.base (w y.1)) :=
      sub_eq_zero.mp (not_not.mp fun hne => hn ⟨x.1,y.1,hne⟩)
    rw [opening, of_apply,e,h]
    rfl
  apply hr.not_ge
  rw [← p.opening_rank hc hd hb Finset.inter_subset_left, he]
  exact (rank_mul_le_left ..).trans ((rank_le_card_width _).trans_eq (Fintype.card_fin _))

theorem residual (hc : cutRank T C ≤ k) (hd : cutRank T D ≤ k)
    (hb : Tight T C D k B) (hr : k < cutRank T (C ∪ (B ∩ S))) :
    ∃ z w : Covectors K n, p.factor B (splice S z w) -
      p.factor B (splice S z p.base) * p.factor B (splice S p.base w) ≠ 0 := by
  obtain ⟨x,y,he⟩ := p.residual_coordinates hc hd hb hr
  exact ⟨weight _ x p.base,weight _ y p.base,he⟩

end TTOrder.Product.Pivot
