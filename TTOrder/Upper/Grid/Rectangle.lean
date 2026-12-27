module

public import TTOrder.Minors

/-! A rank bound on adjacent rectangles propagates to the whole grid.
The pivot may be empty, so rank zero needs no separate argument. -/

@[expose] public section
namespace TTOrder.Grid

open Matrix Relation

variable {K m p : Type} [Field K] [Fintype m] [Fintype p] {k : ℕ}
  {a : Fin k → m} {b : Fin k → p}

/-- A nonsingular minor attaining the rank gives a factorization through
its selected columns and rows. -/
theorem pivot_factor (M : Matrix m p K) (hr : M.rank ≤ k)
    (hd : (M.submatrix a b).det ≠ 0) :
    M = M.submatrix id b * (M.submatrix a b)⁻¹ * M.submatrix a id := by
  let P := M.submatrix a id
  have hs : Submodule.span K (Set.range P.row) = Submodule.span K (Set.range M.row) := by
    apply Submodule.eq_of_le_of_finrank_le
    · apply Submodule.span_mono
      rintro _ ⟨i,rfl⟩
      exact ⟨a i,rfl⟩
    · rw [finrank_span_range_row, finrank_span_range_row]
      have he := P.rank_submatrix_le id b
      change (M.submatrix a b).rank ≤ P.rank at he
      rw [rank_of_det_ne_zero hd, Fintype.card_fin] at he
      exact hr.trans he
  have hex (i : m) : ∃ c : Fin k → K, ∑ j, c j • P.row j = M.row i := by
    apply (Submodule.mem_span_range_iff_exists_fun K).mp
    rw [hs]
    exact Submodule.subset_span ⟨_,rfl⟩
  choose c hc using hex
  let C := Matrix.of c
  have he : M = C * P := by
    ext i j
    have h := congrFun (hc i) j
    rw [Finset.sum_apply] at h
    exact h.symm
  have hcol : M.submatrix id b = C * M.submatrix a b := by
    have h := congrArg (fun A : Matrix m p K => A.submatrix id b) he

    rw [submatrix_mul C P id id b Function.bijective_id] at h
    exact h
  rw [hcol, mul_nonsing_inv_cancel_right _ _ (isUnit_iff_ne_zero.mpr hd)]
  exact he

private theorem corner {M N P Q : Matrix m p K}
    (h : (fromBlocks M N P Q).rank ≤ k) (hd : (M.submatrix a b).det ≠ 0) :
    Q = P.submatrix id b * (M.submatrix a b)⁻¹ * N.submatrix a id := by
  have e := pivot_factor (fromBlocks M N P Q) (a := Sum.inl ∘ a) (b := Sum.inl ∘ b) h hd
  have he := congrArg (fun A : Matrix (m ⊕ m) (p ⊕ p) K =>
    A.submatrix Sum.inr Sum.inr) e

  rw [submatrix_mul _ _ _ id _ Function.bijective_id,
      submatrix_mul _ _ _ id _ Function.bijective_id] at he
  exact he

variable {X Y : Type} {D : X → X → Prop} {E : Y → Y → Prop} {F : X → Y → Matrix m p K}

/-- Eliminate an intermediate pivot first along the second coordinate and then
along the first. The paths may repeat vertices or consist of a single loop. -/
theorem rectangle (hd : ∀ x y, ((F x y).submatrix a b).det ≠ 0)
    (hr : ∀ {x x' y y'}, D x x' → E y y' →
      (fromBlocks (F x y) (F x y') (F x' y) (F x' y')).rank ≤ k)
    {x x' y y'} (hx : TransGen D x x') (hy : TransGen E y y') :
    F x' y' = (F x' y).submatrix id b * ((F x y).submatrix a b)⁻¹ *
      (F x y').submatrix a id := by
  have aux {s s' : X} (hs : D s s') :
      F s' y' = (F s' y).submatrix id b * ((F s y).submatrix a b)⁻¹ *
        (F s y').submatrix a id := by
    induction hy with
    | single h => exact corner (hr hs h) (hd s y)
    | @tail t u _ ht ih =>
      rw [corner (hr hs ht) (hd s t), ih, submatrix_mul _ _ id id b Function.bijective_id,
        submatrix_id_id, submatrix_submatrix, Function.comp_id, Function.id_comp,
        mul_nonsing_inv_cancel_right _ _ (isUnit_iff_ne_zero.mpr (hd s t))]
  induction hx with
  | single h => exact aux h
  | @tail s t _ ht ih =>
    rw [aux ht, ih, submatrix_mul _ _ a id id Function.bijective_id, submatrix_id_id,
      submatrix_mul _ _ a id id Function.bijective_id, submatrix_id_id, submatrix_submatrix,
      Function.comp_id, Function.id_comp, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      nonsing_inv_mul_cancel_right _ _ (isUnit_iff_ne_zero.mpr (hd s y))]

/-- Taking one entry per block, with a consistent row selection on the left
and column selection on the right, gives a matrix of rank at most k. -/
theorem rank_grid [Fintype X] [Fintype Y]
    (hd : ∀ x y, ((F x y).submatrix a b).det ≠ 0)
    (hr : ∀ {x x' y y'}, D x x' → E y y' →
      (fromBlocks (F x y) (F x y') (F x' y) (F x' y')).rank ≤ k)
    (hX : ∀ x x', TransGen D x x') (hY : ∀ y y', TransGen E y y')
    (r : X → m) (c : Y → p) :
    (Matrix.of fun x y => F x y (r x) (c y)).rank ≤ k := by
  cases isEmpty_or_nonempty X with
  | inl h => exact (rank_le_card_height _).trans (by simp)
  | inr h =>
    obtain ⟨x₀⟩ := h
    cases isEmpty_or_nonempty Y with
    | inl h => exact (rank_le_card_width _).trans (by simp)
    | inr h =>
      obtain ⟨y₀⟩ := h
      let U := Matrix.of fun x j => F x y₀ (r x) (b j)
      let V := Matrix.of fun i y => F x₀ y (a i) (c y)
      let W := (F x₀ y₀).submatrix a b
      have he : (Matrix.of fun x y => F x y (r x) (c y)) = U * W⁻¹ * V := by
        ext x y
        rw [of_apply, rectangle hd hr (hX x₀ x) (hY y₀ y)]
        simp only [Matrix.mul_apply, U, V, W, of_apply, submatrix_apply, id_eq]
      rw [he]
      exact (rank_mul_le_left ..).trans ((rank_le_card_width _).trans_eq (Fintype.card_fin _))

end TTOrder.Grid
