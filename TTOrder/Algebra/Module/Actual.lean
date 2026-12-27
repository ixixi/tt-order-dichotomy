module

public import TTOrder.Algebra.Module.Specialized
public import TTOrder.Algebra.Module.Residual

/-! Lower bound on the original tensor cut. Each varied block is selected
from the extracted family and avoids both frozen groups. The two outer
axis sets can be split arbitrarily by the cut. -/

@[expose] public section
namespace TTOrder.Product.Placement

open Module Frozen

variable {I K : Type} [Fintype I] [DecidableEq I] [Field K] {n : I → ℕ}
  {T : Tensor K n} {C D Q : Finset I} {k : ℕ} {F J : Finset (Finset I)}
  {S : Subalgebra K (Matrix (Fin k) (Fin k) K)} {p : Pivot T C D k}
  (w : Placement T C D k J Q)

/-- Dimension of the faithful module at this specialized tensor cut. -/
theorem dimension (h : UniformFamily p.V F J S) (hc : cutRank T C ≤ k)
    (hd : cutRank T D ≤ k) (a : Coord n)
    (hl : w.left.xs.length = spanningSize (finrank K S))
    (hr : w.right.xs.length = spanningSize (finrank K S)) :
    letI : CommRing S := h.commRing
    finrank K (space (p.context S Q (w.background p))) = (w.specialized p).rank := by
  let : CommRing S := h.commRing
  rw [← w.specialized_rank h hc hd a]
  exact (rank_eq _ (w.left.span_points h a hl) (w.right.span_points h a hr)).symm

private theorem evaluated_cost {N : Type} [Fintype N] (h : UniformFamily p.V F J S)
    (hc : cutRank T C ≤ k) (hd : cutRank T D ≤ k) (a : Coord n)
    (hl : w.left.xs.length = spanningSize (finrank K S))
    (hr : w.right.xs.length = spanningSize (finrank K S))
    (x y : Option N → Covectors K n)
    (H : Option N → Option N → S)
    (hm : ∀ i j, H i j = w.opened.value h (splice Q (x i) (y j)))
    (he : H none none = 1)
    (hg : ∀ i j, i ≠ j → H (some i) (some j) = H (some i) none * H none (some j))
    (hn : ∀ i, H (some i) (some i) ≠ H (some i) none * H none (some i)) :
    (w.specialized p).rank + Fintype.card N ≤ cutRank T Q := by
  let : CommRing S := h.commRing
  let f := p.context S Q (w.background p)
  have hs : Separates f := p.context_separates S Q (w.background_base p) a
  let A := blocks fun i j => w.test h (H i j)
  have hu : A.rank ≤ cutRank T Q := by
    let l (i : Option N × Index n) := w.rows p (x i.1) i.2
    let r (j : Option N × Index n) := w.cols p (y j.1) j.2
    have hA : A = Matrix.of fun i j => Oracle.scalar T (splice Q (l i) (r j)) := by
      ext ⟨i,s⟩ ⟨j,t⟩
      change w.test h (H i j) s t = _
      rw [hm,w.test_entry h hc hd]
      rfl
    rw [hA]
    exact splice_rank ..
  refine le_trans ?_ hu
  have eq : A.rank = (blocks fun i j => coordinates f (H i j)).rank :=
    open_lift_eq f (w.left.span_points h a hl) (w.right.span_points h a hr) H
  rw [eq,← w.dimension h hc hd a hl hr]
  simpa only [Fintype.card_fin,f] using
    residual_cost (coordinates f) (coordinates_faithful hs) H none none some some he hg hn

private theorem single_change {U : Type} (g : Group T C D k J) (p : Pivot T C D k)
    (b : U → Finset I) (hb : ∀ i, b i ⊆ g.axes) (z : U → Covectors K n)
    (s : Option U) {i : I} (hi : i ∉ g.axes) :
    (s.elim p.base (fun j => splice (b j) (z j) p.base)) i = p.base i := by
  cases s with
  | none => rfl
  | some j => simp [splice,show i ∉ b j from fun e => hi (hb j e)]

/-- Restoring the opened blocks at the original physical cut costs at
least one additional rank per block. The strict inequalities needed here
come from a split of a maximal block in the implication graph. -/
theorem additional_rank (h : UniformFamily p.V F J S) (hc : cutRank T C ≤ k)
    (hd : cutRank T D ≤ k) (a : Coord n)
    (hl : w.left.xs.length = spanningSize (finrank K S))
    (hr : w.right.xs.length = spanningSize (finrank K S))
    (hs : ∀ B ∈ w.opened.xs, k < cutRank T (C ∪ (B ∩ Q))) :
    (w.specialized p).rank + w.opened.xs.length ≤ cutRank T Q := by
  let N := ↥w.opened.xs.toFinset
  let B : N → Finset I := Subtype.val
  have hm (i : N) : B i ∈ w.opened.xs := List.mem_toFinset.mp i.property
  have ht (i : N) := w.opened.tight _ (hm i)
  have hb (i : N) := w.opened.subset (hm i)
  choose z v hn using fun i : N => p.residual hc hd (ht i) (hs _ (hm i))
  let x (s : Option N) := s.elim p.base (fun i => splice (B i) (z i) p.base)
  let y (s : Option N) := s.elim p.base (fun i => splice (B i) (v i) p.base)
  let H (s t : Option N) := w.opened.value h (splice Q (x s) (y t))
  have hv (s t) : (H s t).val = p.F (splice Q (x s) (y t)) := by
    change p.F (splice w.opened.axes (splice Q (x s) (y t)) p.base) = _
    congr 1
    funext i
    have hx := single_change w.opened p B hb z s (i := i)
    have hy := single_change w.opened p B hb v t (i := i)
    by_cases hi : i ∈ w.opened.axes
    · simp [splice,hi]
    · simp only [splice,ite_eq_right hi,x,y,hx hi,hy hi,ite_self]
  have h₁ (i : N) : (H (some i) none).val = p.factor (B i) (splice Q (z i) p.base) := by
    rw [hv]
    simpa only [x,y,Option.elim,splice_self] using p.same_block Q (B i) (z i) p.base
  have h₂ (i : N) : (H none (some i)).val = p.factor (B i) (splice Q p.base (v i)) := by
    rw [hv]
    simpa only [x,y,Option.elim,splice_self] using p.same_block Q (B i) p.base (v i)
  have card : Fintype.card N = w.opened.xs.length :=
    (Fintype.card_coe _).trans (List.toFinset_card_of_nodup w.opened.nodup)
  rw [← card]
  apply w.evaluated_cost h hc hd a hl hr x y H (fun _ _ => rfl)
  · apply Subtype.ext
    rw [hv]
    change p.F (splice Q p.base p.base) = 1
    simp
  · intro i j hij
    have ds := w.opened.pairwise.forall (hm i) (hm j) (fun e => hij (Subtype.ext e))
    apply Subtype.ext
    rw [Subalgebra.coe_mul,h₁,h₂,hv]
    exact p.off_diagonal (ht i) ds Q (z i) (v j)
  · intro i h'
    apply hn i
    apply sub_eq_zero.mpr
    have e := congrArg Subtype.val h'
    rw [Subalgebra.coe_mul,h₁,h₂,hv] at e
    exact (p.same_block Q (B i) (z i) (v i)).symm.trans e

end TTOrder.Product.Placement
