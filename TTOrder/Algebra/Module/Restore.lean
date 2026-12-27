module

public import TTOrder.Algebra.Module.Actual
public import TTOrder.Algebra.Module.Absorb

/-! Restore every coordinate of a selected group and compare directly
with the tensor cut. A whole group is absorbed using just the frozen
group on its side, even if the opposite group is empty. -/

@[expose] public section
namespace TTOrder.Product.Placement

open Module Frozen

variable {I K : Type} [Fintype I] [DecidableEq I] [Field K] {n : I → ℕ}
  {T : Tensor K n} {C D Q : Finset I} {k : ℕ} {F J : Finset (Finset I)}
  {S : Subalgebra K (Matrix (Fin k) (Fin k) K)} {p : Pivot T C D k}
  (w : Placement T C D k J Q)

noncomputable def restoredCut (h : UniformFamily p.V F J S) :=
  blocks fun x y : Labels n => w.test h (w.opened.value h (splice Q (rest p x) (rest p y)))

theorem restored_rank (h : UniformFamily p.V F J S)
    (hc : cutRank T C ≤ k) (hd : cutRank T D ≤ k) (a : Coord n) :
    (w.restoredCut h).rank = cutRank T Q := by
  let l (i : Labels n × Index n) := w.rows p (rest p i.1) i.2
  let r (i : Labels n × Index n) := w.cols p (rest p i.1) i.2
  have he : w.restoredCut h =
      Matrix.of fun i j => Oracle.scalar T (splice Q (l i) (r j)) := by
    ext ⟨x,i⟩ ⟨y,j⟩
    exact w.test_entry h hc hd _ _ _ _
  refine le_antisymm ((congrArg Matrix.rank he).trans_le (splice_rank T Q l r)) ?_
  let u (x : Coord n) : Labels n := fun i => some (x i)
  let ix (x : Coord n) : Labels n × Index n := (u x, x, x, u x)
  have hrest (x : Coord n) : rest p (u x) = point K x := rfl
  have hx : (w.restoredCut h).submatrix ix ix = fullCut T Q := by
    rw [he]
    ext x y
    have h₁ : l (ix x) = point K x := by simp [l,ix,rows,hrest]
    have h₂ : r (ix y) = point K y := by simp [r,ix,cols,hrest]
    have hxy : splice Q (point K x) (point K y) = point K (patch Q x y) := by
      funext i j
      by_cases hi : i ∈ Q <;> simp [splice,point,patch,hi]
    rw [Matrix.submatrix_apply,Matrix.of_apply,h₁,h₂,hxy]
    simpa [Oracle.scalar,point,fullCut,contracted,weight] using
      contracted_coordinate T (L := ∅) (R := ∅) (by simp) (patch Q x y)
  rw [← fullCut_rank T Q a,← hx]
  exact Matrix.rank_submatrix_le ..

/-- No external factor is discarded. The actual tensor cut is represented
on the same module as the cut with the selected group at its base. -/
theorem open_rank (h : UniformFamily p.V F J S) (hc : cutRank T C ≤ k)
    (hd : cutRank T D ≤ k) (a : Coord n)
    (hl : w.left.xs.length = spanningSize (finrank K S))
    (hr : w.right.xs.length = spanningSize (finrank K S)) :
    letI : CommRing S := h.commRing
    cutRank T Q = (blocks fun x y : Labels n =>
      coordinates (p.context S Q (w.background p))
        (w.opened.value h (splice Q (rest p x) (rest p y)))).rank := by
  let : CommRing S := h.commRing
  rw [← w.restored_rank h hc hd a]
  exact open_lift_eq _ (w.left.span_points h a hl) (w.right.span_points h a hr)
    (fun x y => w.opened.value h (splice Q (rest p x) (rest p y)))

private theorem base_value (h : UniformFamily p.V F J S) :
    w.opened.value h (rest p (fun _ => none)) = 1 :=
  Subtype.ext (p.factor_base _)

private theorem copy_rank {m m' v v' : Type} [Finite v] [Finite v']
    (M : Matrix m v K) (r : m' → m) (c : v' → v)
    (s : m → m') (t : v → v') (hr : r ∘ s = id) (hc : c ∘ t = id) :
    (M.submatrix r c).rank = M.rank := by
  refine le_antisymm (M.rank_submatrix_le ..) ?_
  have h := (M.submatrix r c).rank_submatrix_le s t
  rwa [Matrix.submatrix_submatrix, hr,hc, Matrix.submatrix_id_id] at h

theorem absorb_left_rank (h : UniformFamily p.V F J S) (hc : cutRank T C ≤ k)
    (hd : cutRank T D ≤ k) (a : Coord n)
    (hl : w.left.xs.length = spanningSize (finrank K S)) (ho : w.opened.axes ⊆ Q) :
    cutRank T Q = (w.specialized p).rank := by
  let : CommRing S := h.commRing
  let f := p.context S Q (w.background p)
  let l := fun x => w.left.value h (point K x)
  let r := fun y => w.right.value h (point K y)
  let F := fun x => w.opened.value h (rest p x)
  let M := matrix f (absorb l F) r 1
  have he : w.restoredCut h = M.submatrix
      (fun x => ((x.2.1,x.1),x.2.2)) (fun y => y.2) := by
    ext ⟨x,i⟩ ⟨y,j⟩
    have hv : w.opened.value h (splice Q (rest p x) (rest p y)) = F x :=
      Subtype.ext (p.congr_factor (fun t ht => by simp [splice,ho ht]))
    change w.test h (w.opened.value h (splice Q (rest p x) (rest p y))) i j =
      M ((i.1,x),i.2) j
    rw [hv]
    change f i.2 j.2 (l i.1 * F x * r j.1) = f i.2 j.2 (l i.1 * F x * 1 * r j.1)
    rw [mul_one]
  rw [← w.restored_rank h hc hd a,he,← w.specialized_rank h hc hd a]
  have eq : M.rank = (w.test h 1).rank :=
    absorb_left f (F := F) (z := fun _ => none) (w.left.span_points h a hl) r (w.base_value h) 1
  rw [← eq]
  let b : Labels n := fun _ => none
  exact copy_rank M _ _ (fun x => (x.1.2,x.1.1,x.2)) (fun y => (b,y)) rfl rfl

theorem absorb_right_rank (h : UniformFamily p.V F J S) (hc : cutRank T C ≤ k)
    (hd : cutRank T D ≤ k) (a : Coord n)
    (hr : w.right.xs.length = spanningSize (finrank K S)) (ho : Disjoint w.opened.axes Q) :
    cutRank T Q = (w.specialized p).rank := by
  let : CommRing S := h.commRing
  let f := p.context S Q (w.background p)
  let l := fun x => w.left.value h (point K x)
  let r := fun y => w.right.value h (point K y)
  let F := fun x => w.opened.value h (rest p x)
  let M := matrix f l (absorb r F) 1
  have he : w.restoredCut h = M.submatrix
      (fun x => x.2) (fun y => ((y.2.1,y.1),y.2.2)) := by
    ext ⟨x,i⟩ ⟨y,j⟩
    have hv : w.opened.value h (splice Q (rest p x) (rest p y)) = F y :=
      Subtype.ext (p.congr_factor (fun t ht => by simp [splice,Finset.disjoint_left.mp ho ht]))
    change w.test h (w.opened.value h (splice Q (rest p x) (rest p y))) i j =
      M i ((j.1,y),j.2)
    rw [hv]
    change f i.2 j.2 (l i.1 * F y * r j.1) = f i.2 j.2 (l i.1 * 1 * (r j.1 * F y))
    rw [mul_one,mul_assoc,mul_comm (F y)]
  rw [← w.restored_rank h hc hd a,he,← w.specialized_rank h hc hd a]
  have eq : M.rank = (w.test h 1).rank :=
    absorb_right f (F := F) (z := fun _ => none) l (w.right.span_points h a hr) (w.base_value h) 1
  rw [← eq]
  let b : Labels n := fun _ => none
  exact copy_rank M _ _ (fun x => (b,x)) (fun y => (y.1.2,y.1.1,y.2)) rfl rfl

end TTOrder.Product.Placement
