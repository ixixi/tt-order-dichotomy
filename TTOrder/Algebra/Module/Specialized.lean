module

public import TTOrder.Algebra.Module.Placement

/-! The specialized test matrix and the actual product contraction
have equal rank. The full test matrix retains the other physical axes,
including those inside external blocks split by the current cut. -/

@[expose] public section
namespace TTOrder.Product.Placement

variable {I K : Type} [Fintype I] [DecidableEq I] [Field K] {n : I → ℕ}
  {T : Tensor K n} {C D Q : Finset I} {k : ℕ} {F J : Finset (Finset I)}
  {S : Subalgebra K (Matrix (Fin k) (Fin k) K)} {p : Pivot T C D k}
  (w : Placement T C D k J Q)

theorem base_entry (h : UniformFamily p.V F J S) (hc : cutRank T C ≤ k)
    (hd : cutRank T D ≤ k) (x y : Index n) :
    w.test h 1 x y = Oracle.scalar T (splice Q (w.rows p p.base x) (w.cols p p.base y)) := by
  have he : w.opened.value h (splice Q p.base p.base) = 1 := by
    apply Subtype.ext
    change p.factor w.opened.axes (splice Q p.base p.base) = 1
    simp
  rw [← he,w.test_entry h hc hd]

theorem retained_disjoint :
    Disjoint (Q \ w.opened.axes) (Qᶜ \ w.opened.axes) :=
  Disjoint.mono Finset.sdiff_subset Finset.sdiff_subset disjoint_compl_right

def specialized (p : Pivot T C D k) :=
  contracted T (Q \ w.opened.axes) (Qᶜ \ w.opened.axes) w.retained_disjoint p.base

private theorem base_on_opened (p : Pivot T C D k) (x y : Index n)
    {i : I} (hi : i ∈ w.opened.axes) :
    splice Q (w.rows p p.base x) (w.cols p p.base y) i = p.base i := by
  have hn := Finset.disjoint_left.mp w.opened.outside hi
  simp only [rows,cols,splice,ite_eq_right hn,ite_eq_right (Finset.disjoint_left.mp w.dl hi),
      ite_eq_right (Finset.disjoint_left.mp w.dr hi),ite_eq_left hi,ite_self]

theorem specialized_rank (h : UniformFamily p.V F J S) (hc : cutRank T C ≤ k)
    (hd : cutRank T D ≤ k) (a : Coord n) :
    (w.test h 1).rank = (w.specialized p).rank := by
  apply le_antisymm
  · obtain ⟨f,g,he⟩ := rank_minor (w.test h 1)
    have eq : (w.test h 1).submatrix f g =
        Oracle.testMatrix T (Q \ w.opened.axes) (Qᶜ \ w.opened.axes)
          (w.rows p p.base ∘ f) (w.cols p p.base ∘ g) p.base := by
      ext i j
      rw [Matrix.submatrix_apply,w.base_entry h hc hd,Oracle.testMatrix,Matrix.of_apply]
      congr 1
      funext t
      by_cases ht : t ∈ w.opened.axes
      · rw [w.base_on_opened _ _ _ ht]
        simp [Oracle.probes,ht]
      by_cases hq : t ∈ Q <;> simp [Oracle.probes,splice,ht,hq]
    have hr := Oracle.testMatrix_le T w.retained_disjoint
      (w.rows p p.base ∘ f) (w.cols p p.base ∘ g) p.base
    rw [← eq,Matrix.rank_of_det_ne_zero he,Fintype.card_fin] at hr
    exact hr
  · let extend {U : Finset I} (l : Cells n U) : Coord n :=
      fun i => if hi : i ∈ U then l ⟨i,hi⟩ else a i
    let ix {U : Finset I} (l : Cells n U) : Index n := (extend l,extend l,fun i => some (extend l i))
    have eq : w.specialized p = (w.test h 1).submatrix
        (ix (U := Q \ w.opened.axes)) (ix (U := Qᶜ \ w.opened.axes)) := by
      ext l r
      rw [Matrix.submatrix_apply,w.base_entry h hc hd]
      apply Finset.sum_congr rfl
      intro u _
      congr 1
      apply Finset.prod_congr rfl
      intro i _
      by_cases hi : i ∈ w.opened.axes
      · rw [w.base_on_opened _ _ _ hi]
        simp [weight,hi]
      by_cases hq : i ∈ Q <;>
        simp [weight,hi,hq,splice,rows,cols,ix,rest,extend,ite_apply,point]
    rw [eq]
    exact Matrix.rank_submatrix_le ..

end TTOrder.Product.Placement
