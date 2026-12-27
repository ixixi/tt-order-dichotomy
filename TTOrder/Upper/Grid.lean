module

public import TTOrder.Upper.Endpoints
public import TTOrder.Upper.Grid.Rectangle
public import TTOrder.Upper.Grid.Interpolation

/-! Local detection over an infinite evaluation field. A line of product
evaluations joins a maximizing point for the original groups to the grid
of coordinate evaluations for the enlarged groups. The unused axes move
on the same line, so the two maximizing evaluations need not agree. -/

@[expose] public section
namespace TTOrder

variable {I K : Type} [Fintype I] [DecidableEq I] [Field K] {n : I → ℕ}
  {L R A B C D : Finset I}

namespace Grid

private def mix (z w : Covectors K n) (t : K) (x : Cells n A) (y : Cells n B) :
    Covectors K n := fun i v => (1 - t) * z i v + t * weight A x (weight B y w) i v

open Polynomial in
private theorem entry_polynomial (T : Tensor K n) (hd : Disjoint L R) (z w : Covectors K n)
    (x : Cells n A) (y : Cells n B) (l : Cells n L) (r : Cells n R) :
    ∃ q : K[X], ∀ t, q.eval t = contracted T L R hd (mix z w t x y) l r := by
  have hp (i : I) (v : Fin (n i)) : ∃ p : K[X], ∀ t,
      p.eval t = weight L l (weight R r (mix z w t x y)) i v := by
    by_cases h : i ∈ L ∨ i ∈ R
    · refine ⟨Polynomial.C (weight L l (weight R r z) i v), ?_⟩
      intro t
      rw [eval_C]
      rcases h with h | h <;> simp [weight, h]
    · push Not at h
      refine ⟨(1 - X) * Polynomial.C (z i v) +
        X * Polynomial.C (weight A x (weight B y w) i v), ?_⟩
      intro t
      simp only [eval_add, eval_mul, eval_sub, eval_one, eval_C, eval_X]
      simp [weight, h.1, h.2, mix]
  choose p he using hp
  refine ⟨∑ a : Coord n, Polynomial.C (T a) * ∏ i, p i (a i), fun t => ?_⟩
  simp only [eval_finsetSum, eval_mul, eval_prod, eval_C, he, contracted, Matrix.of_apply]

private theorem endpoint (T : Tensor K n) (hd : Disjoint L R) (hab : Disjoint A B)
    (hl : L ⊆ A) (hr : R ⊆ B) (z w : Covectors K n) (x : Cells n A) (y : Cells n B) :
    contracted T L R hd (mix z w 1 x y) (fun i => x ⟨i,hl i.property⟩)
      (fun i => y ⟨i,hr i.property⟩) = contracted T A B hab w x y := by
  simp only [contracted, Matrix.of_apply]
  apply Finset.sum_congr rfl
  intro a _
  congr 1
  apply Finset.prod_congr rfl
  intro i _
  by_cases hi : i ∈ L
  · simp [weight, hi, hl hi]
  by_cases hj : i ∈ R
  · simp [weight, hi, hj, hr hj, Finset.disjoint_right.mp hab (hr hj)]
  simp [weight, hi, hj, mix]

private def Step (L A C : Finset I) : Prop :=
  C = L ∨ ∃ i ∈ A, i ∉ L ∧ C = insert i L

omit [Fintype I] in
private theorem bounds (hl : L ⊆ A) (h : Step L A C) : L ⊆ C ∧ C ⊆ A := by
  rcases h with rfl | ⟨i,hi,_,rfl⟩
  · exact ⟨Finset.Subset.refl _,hl⟩
  · exact ⟨Finset.subset_insert ..,Finset.insert_subset hi hl⟩

private def Near (L : Finset I) (x x' : Cells n A) : Prop :=
  ∃ C, Step L A C ∧ ∀ i : {i // i ∈ A}, i.val ∉ C → x i = x' i

omit [Fintype I] in
private theorem connected (L : Finset I) (x x' : Cells n A) :
    Relation.TransGen (Near L) x x' := by
  let f (S : Finset I) : Cells n A := fun i => if i.val ∈ S then x' i else x i
  have aux (S : Finset I) (hs : S ⊆ A) : Relation.TransGen (Near L) x (f S) := by
    induction S using Finset.induction_on with
    | empty =>
      exact .single ⟨L,.inl rfl,fun i _ => by simp [f]⟩
    | @insert j S _ ih =>
      have h := Finset.insert_subset_iff.mp hs
      apply (ih h.2).tail
      refine ⟨insert j L,?_,?_⟩
      · by_cases hj : j ∈ L
        · exact .inl (Finset.insert_eq_of_mem hj)
        · exact .inr ⟨j,h.1,hj,rfl⟩
      · intro i hi
        have hij : i.val ≠ j := fun e => hi (Finset.mem_insert.mpr (.inl e))
        simp [f,hij]
  have e : f A = x' := by funext i; simp [f,i.property]
  exact e ▸ aux A (Finset.Subset.refl _)

omit [Fintype I] in
private theorem weights_congr {z w : Covectors K n} (h : ∀ i ∈ C, z i = w i) :
    leftWeights C L z = leftWeights C L w := by
  ext l x
  apply Finset.prod_congr rfl
  intro i _
  simp [weight,h _ i.property]

private theorem outside_congr (T : Tensor K n) (hcd : Disjoint C D) {z w : Covectors K n}
    (h : ∀ i, i ∉ C → i ∉ D → z i = w i) :
    contracted T C D hcd z = contracted T C D hcd w := by
  ext l r
  apply Finset.sum_congr rfl
  intro x _
  congr 1
  apply Finset.prod_congr rfl
  intro i _
  by_cases hi : i ∈ C
  · simp [weight,hi]
  by_cases hj : i ∈ D
  · simp [weight,hj]
  simp [weight,hi,hj,h i hi hj]

/-- The four evaluations at neighboring cells are images of one small
opening. The left map only depends on the row cell and the right map
only depends on the column cell. -/
private theorem adjacent_rank (T : Tensor K n) (hd : Disjoint L R) (hab : Disjoint A B)
    (hl : L ⊆ A) (hr : R ⊆ B) (z w : Covectors K n) (t : K) {k : ℕ}
    (hs : ∀ {C D}, Step L A C → Step R B D → partialRank T C D ≤ k)
    {x x' : Cells n A} {y y' : Cells n B} (hx : Near L x x') (hy : Near R y y') :
    (Matrix.fromBlocks (contracted T L R hd (mix z w t x y))
      (contracted T L R hd (mix z w t x y')) (contracted T L R hd (mix z w t x' y))
      (contracted T L R hd (mix z w t x' y'))).rank ≤ k := by
  obtain ⟨C,hc,ex⟩ := hx
  obtain ⟨D,hD,ey⟩ := hy
  obtain ⟨hlc,hca⟩ := bounds hl hc
  obtain ⟨hrd,hdb⟩ := bounds hr hD
  have hcd := Disjoint.mono hca hdb hab
  let U (u : Cells n A) := leftWeights C L (mix z w t u y)
  let V (v : Cells n B) := (leftWeights D R (mix z w t x v)).transpose
  let M := contracted T C D hcd (mix z w t x y)
  have he (u : Cells n A) (v : Cells n B)
      (hu : ∀ i : {i // i ∈ A}, i.val ∉ C → x i = u i)
      (hv : ∀ i : {i // i ∈ B}, i.val ∉ D → y i = v i) :
      contracted T L R hd (mix z w t u v) = U u * M * V v := by
    have eu : leftWeights C L (mix z w t u v) = U u := by
      apply weights_congr
      intro i hi
      funext j
      simp [mix,weight,hca hi]
    have ev : leftWeights D R (mix z w t u v) = leftWeights D R (mix z w t x v) := by
      apply weights_congr
      intro i hi
      funext j
      simp [mix,weight,Finset.disjoint_right.mp hab (hdb hi)]
    have em : contracted T C D hcd (mix z w t u v) = M := by
      apply outside_congr
      intro i hi hj
      funext j
      by_cases ha : i ∈ A
      · simp [mix,weight,ha,hu ⟨i,ha⟩ hi]
      by_cases hb : i ∈ B
      · simp [mix,weight,ha,hb,hv ⟨i,hb⟩ hj]
      simp [mix,weight,ha,hb]
    rw [contracted_enlarge T hd hcd _ hlc hrd,eu,ev,em]
  rw [he x y (fun _ _ => rfl) (fun _ _ => rfl), he x y' (fun _ _ => rfl) ey,
    he x' y ex (fun _ _ => rfl), he x' y' ex ey,
    ← Matrix.fromRows_mul_fromCols, ← Matrix.fromRows_mul]
  exact (Matrix.rank_mul_le_left ..).trans ((Matrix.rank_mul_le_right ..).trans
    ((rank_le_partialRank T hcd _).trans (hs hc hD)))

private theorem no_gain [Infinite K] (T : Tensor K n) (hab : Disjoint A B)
    (hl : L ⊆ A) (hr : R ⊆ B)
    (hs : ∀ {C D}, Step L A C → Step R B D → partialRank T C D ≤ partialRank T L R) :
    partialRank T A B ≤ partialRank T L R := by
  have hd := Disjoint.mono hl hr hab
  obtain ⟨z,hz⟩ := partialRank_attained T hd
  obtain ⟨w,hw⟩ := partialRank_attained T hab
  obtain ⟨a,b,he⟩ := rank_minor (contracted T L R hd z)
  let F := fun (t : K) (x : Cells n A) (y : Cells n B) => contracted T L R hd (mix z w t x y)
  let r (x : Cells n A) : Cells n L := fun i => x ⟨i,hl i.property⟩
  let c (y : Cells n B) : Cells n R := fun i => y ⟨i,hr i.property⟩
  let M (t : K) := Matrix.of fun x y => F t x y (r x) (c y)
  have hzero (x : Cells n A) (y : Cells n B) : ((F 0 x y).submatrix a b).det ≠ 0 := by
    have ez : mix z w 0 x y = z := by funext i v; simp [mix]
    simpa only [F,ez] using he
  have hone : M 1 = contracted T A B hab w := by
    ext x y
    exact endpoint T hd hab hl hr z w x y
  obtain ⟨t,ht,hm⟩ := interpolate F (entry_polynomial T hd z w) hzero M
    (fun x y => entry_polynomial T hd z w x y (r x) (c y))
  rw [hone,hw] at hm
  refine hm.trans (le_trans ?_ hz.le)
  refine rank_grid ht ?_ (connected L) (connected R) r c
  intro x x' y y' hx hy
  exact (adjacent_rank T hd hab hl hr z w t hs hx hy).trans_eq hz.symm

end Grid

open Grid in
/-- Local detection for arbitrary enlarged groups. No condition that the
enlarged groups exhaust the axes is needed. -/
theorem gain_partial [Infinite K] (T : Tensor K n) (hab : Disjoint A B)
    (hl : L ⊆ A) (hr : R ⊆ B) (h : partialRank T L R < partialRank T A B) :
    (∃ i ∈ A, i ∉ L ∧ partialRank T L R < partialRank T (insert i L) R) ∨
    (∃ j ∈ B, j ∉ R ∧ partialRank T L R < partialRank T L (insert j R)) ∨
    (∃ i ∈ A, i ∉ L ∧ ∃ j ∈ B, j ∉ R ∧
      partialRank T L R < partialRank T (insert i L) (insert j R)) := by
  by_contra hn
  apply h.not_ge
  apply no_gain T hab hl hr
  rintro C D (rfl | ⟨i,hi,hil,rfl⟩) (rfl | ⟨j,hj,hjr,rfl⟩)
  · exact le_rfl
  · exact le_of_not_gt fun g => hn (.inr (.inl ⟨j,hj,hjr,g⟩))
  · exact le_of_not_gt fun g => hn (.inl ⟨i,hi,hil,g⟩)
  · exact le_of_not_gt fun g => hn (.inr (.inr ⟨i,hi,hil,j,hj,hjr,g⟩))

/-- The combinatorial search interface at complete cuts. Evaluations are
taken over an infinite field, which may be an extension of the input field. -/
theorem gain_local [Infinite K] (T : Tensor K n) : LocalGain (cutRank T) (partialRank T) := by
  intro L R S hl hr h
  have hsub : R ⊆ Sᶜ := fun i hi => Finset.mem_compl.mpr (Finset.disjoint_right.mp hr hi)
  rw [← partialRank_compl T S] at h
  simpa only [Finset.mem_compl] using gain_partial T disjoint_compl_right hl hsub h

end TTOrder
