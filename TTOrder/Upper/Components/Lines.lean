module

public import TTOrder.Minors

/-! Rank-one matrix families. Closure under addition suffices to force
a common column or row line, also in characteristic two. -/

@[expose] public section
namespace TTOrder

variable {K m p d : Type} [Field K] [Finite p]

/-- The two-by-two minors vanish when the rank is at most one. -/
theorem rank_one_minor {M : Matrix m p K} (h : M.rank ≤ 1) (a i : m) (b j : p) :
    M a b * M i j = M a j * M i b := by
  let f : Fin 2 → m := fun u => if u = 0 then a else i
  let g : Fin 2 → p := fun u => if u = 0 then b else j
  have he : (M.submatrix f g).det = 0 := by
    by_contra hn
    have hr := (M.rank_submatrix_le f g).trans h
    rw [Matrix.rank_of_det_ne_zero hn, Fintype.card_fin] at hr
    omega
  simpa [Matrix.det_fin_two, f, g, sub_eq_zero] using he

/-- An additive family of matrices of rank at most one has either
one common left factor or one common right factor. -/
theorem common_line (M : d → Matrix m p K) (hr : ∀ u, (M u).rank ≤ 1)
    (ha : ∀ u v, ∃ w, M w = M u + M v) :
    (∃ (l : m → K) (r : d → p → K), ∀ u i j, M u i j = l i * r u j) ∨
    (∃ (l : d → m → K) (r : p → K), ∀ u i j, M u i j = l u i * r j) := by
  by_cases hz : ∀ u i j, M u i j = 0
  · exact .inl ⟨0, 0, fun u i j => by simp [hz]⟩
  push Not at hz
  obtain ⟨o,a,b,h⟩ := hz
  let c := M o a b
  let l (i : m) := M o i b / c
  let r (j : p) := M o a j / c
  have hl (i) : c * l i = M o i b := mul_div_cancel₀ _ h
  have hj (j) : c * r j = M o a j := mul_div_cancel₀ _ h
  have hp (i j) : M o i j = c * l i * r j := by
    apply mul_left_cancel₀ h
    rw [rank_one_minor (hr o), hl]
    change _ = c * (M o i b * r j)
    rw [mul_left_comm, hj, mul_comm]
  let X u i := M u i b - l i * M u a b
  let Y u j := M u a j - M u a b * r j
  have he (u i j) : M u i j = l i * M u a j + X u i * r j := by
    obtain ⟨w,hw⟩ := ha o u
    have hs := rank_one_minor (hr w) a i b j
    simp only [hw, Matrix.add_apply, add_mul, mul_add, rank_one_minor (hr o) a i b j,
      rank_one_minor (hr u) a i b j] at hs
    simp only [add_assoc, add_left_cancel_iff] at hs
    simp only [← add_assoc, add_right_cancel_iff] at hs
    apply mul_left_cancel₀ h
    calc
      _ = M u a j * M o i b + M o a j * M u i b - M u a b * M o i j := by
        rw [← hs,add_sub_cancel_left]
      _ = _ := by
        rw [hp i j, ← hl i, ← hj j]
        change _ = c * _
        unfold X
        ring
  have hxy (u i j) : X u i * Y u j = 0 := by
    calc
      _ = M u a j * M u i b - M u a b * M u i j := by rw [he u i j]; unfold X Y; ring
      _ = 0 := by rw [rank_one_minor (hr u),sub_self]
  by_cases hx : ∀ u i, X u i = 0
  · exact .inl ⟨l, fun u => M u a, fun u i j => by rw [he, hx, zero_mul, add_zero]⟩
  push Not at hx
  obtain ⟨u,i,hu⟩ := hx
  have hy (v j) : Y v j = 0 := by
    obtain ⟨w,hw⟩ := ha u v
    have ex : X w i = X u i + X v i := by simp only [X,hw,Matrix.add_apply]; ring
    have ey : Y w j = Y u j + Y v j := by simp only [Y,hw,Matrix.add_apply]; ring
    have e := hxy w i j
    rw [ex,ey,(mul_eq_zero.mp (hxy u i j)).resolve_left hu,zero_add,add_mul,hxy,add_zero] at e
    exact (mul_eq_zero.mp e).resolve_left hu
  refine .inr ⟨fun v s => M v s b,r,fun v s j => ?_⟩
  rw [he, sub_eq_zero.mp (hy v j)]
  unfold X
  ring

end TTOrder
