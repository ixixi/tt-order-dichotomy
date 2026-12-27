module

public import TTOrder.Cost.Oracle.Sparse.Determinant

/-! Sparse outside evaluations for a prescribed minor. Pruning the
coordinate support on one axis preserves the previously pruned axes.
Zero need not belong to the alphabet of allowed nonzero entries. -/

@[expose] public section
namespace TTOrder.Oracle

variable {K I : Type} [Field K] [Fintype I] [DecidableEq I] {n : I → ℕ}
  {L R : Finset I} {j : ℕ}

namespace Sparse

def prune (z : Covectors K n) (i : I) (Y : Finset (Fin (n i))) : Covectors K n :=
  Function.update z i (fun v => if v ∈ Y then z i v else 0)

omit [Fintype I] in
theorem prune_univ (z : Covectors K n) (i : I) : prune z i Finset.univ = z := by
  funext a v
  by_cases h : a = i
  · subst a; simp [prune]
  · simp [prune,h]

/-- Coordinates on retained axes have no effect on the outside contraction. -/
theorem prune_retained (T : Tensor K n) (hd : Disjoint L R) (z : Covectors K n)
    {i : I} (hi : i ∈ L ∨ i ∈ R) (Y : Finset (Fin (n i))) :
    contracted T L R hd (prune z i Y) = contracted T L R hd z := by
  ext l r
  apply Finset.sum_congr rfl
  intro a _
  congr 1
  apply Finset.prod_congr rfl
  intro b _
  by_cases he : b = i
  · subst b
    rcases hi with h | h <;> simp [weight,h]
  · simp [weight,prune,he]

/-- At a free axis, retaining a subset of coordinates is a sum over its
individual coordinates, with the original scalar multipliers. -/
theorem prune_sum (T : Tensor K n) (hd : Disjoint L R) (z : Covectors K n)
    (r : Fin j → Cells n L) (c : Fin j → Cells n R)
    {i : I} (hl : i ∉ L) (hr : i ∉ R) (Y : Finset (Fin (n i))) :
    (contracted T L R hd (prune z i Y)).submatrix r c =
      ∑ v ∈ Y, (contracted T L R hd (prune z i {v})).submatrix r c := by
  ext u v
  let g (a : Coord n) (w : Covectors K n) :=
    T a * ∏ b, weight L (r u) (weight R (c v) w) b (a b)
  have he (a : Coord n) (U : Finset (Fin (n i))) :
      g a (prune z i U) = if a i ∈ U then g a z else 0 := by
    split
    · rename_i hi
      unfold g
      congr 1
      apply Finset.prod_congr rfl
      intro b _
      by_cases hb : b = i
      · subst b; simp [weight,prune,hi]
      · simp [weight,prune,hb]
    · rename_i hi
      apply mul_eq_zero_of_right
      apply Finset.prod_eq_zero (Finset.mem_univ i)
      simp [weight,prune,hl,hr,hi]
  rw [Matrix.sum_apply]
  change ∑ a, g a (prune z i Y) = ∑ w ∈ Y, ∑ a, g a (prune z i {w})
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  simp [he]

theorem prune_axis (T : Tensor K n) (hd : Disjoint L R)
    (r : Fin j → Cells n L) (c : Fin j → Cells n R)
    {z : Covectors K n} (hn : ((contracted T L R hd z).submatrix r c).det ≠ 0) (i : I) :
    ∃ Y : Finset (Fin (n i)), Y.card ≤ j ∧
      ((contracted T L R hd (prune z i Y)).submatrix r c).det ≠ 0 := by
  by_cases hi : i ∈ L ∨ i ∈ R
  · exact ⟨∅,Nat.zero_le _,by rwa [prune_retained T hd z hi]⟩
  push Not at hi
  have he := prune_sum T hd z r c hi.1 hi.2
  have h := he Finset.univ
  rw [prune_univ] at h
  rw [h] at hn
  obtain ⟨Y,hY,hy⟩ := sparse_det _ hn
  exact ⟨Y,hY,by rwa [he Y]⟩

end Sparse

open Sparse

variable [DecidableEq K]

/-- Preserve a fixed minor by replacing some entries of each outside
covector by zero. This operation never introduces a new nonzero value. -/
theorem sparse_minor (T : Tensor K n) (hd : Disjoint L R)
    (r : Fin j → Cells n L) (c : Fin j → Cells n R)
    {z : Covectors K n} (hn : ((contracted T L R hd z).submatrix r c).det ≠ 0) :
    ∃ w : Covectors K n, (∀ i, (Finset.univ.filter (fun v => w i v ≠ 0)).card ≤ j) ∧
      (∀ i v, w i v ≠ 0 → w i v = z i v) ∧
      ((contracted T L R hd w).submatrix r c).det ≠ 0 := by
  suffices aux : ∀ U : Finset I, ∃ w : Covectors K n,
      (∀ i ∈ U, (Finset.univ.filter (fun v => w i v ≠ 0)).card ≤ j) ∧
      (∀ i v, w i v ≠ 0 → w i v = z i v) ∧
      ((contracted T L R hd w).submatrix r c).det ≠ 0 by
    obtain ⟨w,hw,he⟩ := aux Finset.univ
    exact ⟨w,fun i => hw i (Finset.mem_univ _),he⟩
  intro U
  induction U using Finset.induction_on with
  | empty => exact ⟨z,by simp,fun _ _ _ => rfl,hn⟩
  | @insert i U hi ih =>
    obtain ⟨w,hw,he,hm⟩ := ih
    obtain ⟨Y,hY,hy⟩ := prune_axis T hd r c hm i
    refine ⟨prune w i Y,?_,?_,hy⟩
    · intro a ha
      rcases Finset.mem_insert.mp ha with rfl | ha
      · apply le_trans (Finset.card_le_card ?_) hY
        intro v hv
        by_contra hv'
        exact (Finset.mem_filter.mp hv).2 (by simp [prune,hv'])
      · have hne : a ≠ i := fun e => hi (e ▸ ha)
        simpa only [prune,Function.update_of_ne hne] using hw a ha
    · intro a v hv
      by_cases h : a = i
      · subst a
        simp only [prune,Function.update_self] at hv ⊢
        split at hv
        · rename_i h
          rw [ite_eq_left h]
          exact he _ _ hv
        · contradiction
      · simp only [prune,Function.update_of_ne h] at hv ⊢
        exact he _ _ hv

/-- The finite grid may be restricted to at most j nonzero coordinates
per axis. Each retained value belongs to the original alphabet. -/
theorem sparse_grid_threshold (T : Tensor K n) (hd : Disjoint L R)
    {S : Finset K} (hs : j < S.card) :
    j ≤ partialRank T L R ↔ ∃ w : Covectors K n,
      (∀ i, (Finset.univ.filter (fun v => w i v ≠ 0)).card ≤ j ∧
        ∀ v, w i v ≠ 0 → w i v ∈ S) ∧
      ∃ (r : Fin j → Cells n L) (c : Fin j → Cells n R),
        ((contracted T L R hd w).submatrix r c).det ≠ 0 := by
  constructor
  · intro hj
    obtain ⟨z,hz,r,c,hm⟩ := (grid_threshold T hd hs).mp hj
    obtain ⟨w,hw,he,hn⟩ := sparse_minor T hd r c hm
    exact ⟨w,fun i => ⟨hw i,fun v h => (he i v h).symm ▸ hz i v⟩,r,c,hn⟩
  · rintro ⟨w,_,r,c,hn⟩
    exact ((minor_iff _).mpr ⟨r,c,hn⟩).trans (rank_le_partialRank T hd w)

end TTOrder.Oracle
