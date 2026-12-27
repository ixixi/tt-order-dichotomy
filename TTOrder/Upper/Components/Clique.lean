module

public import TTOrder.Upper.Grid
public import TTOrder.Upper.Components.Lines

/-! A missing edge between two axes forbids a third axis adjacent to
both. Simultaneous attainment uses one parameter over an infinite field. -/

@[expose] public section
namespace TTOrder

variable {I K : Type} [Fintype I] [DecidableEq I] [Field K] {n : I → ℕ}
  {L R A B : Finset I} {i j k : I}

open Polynomial in
private theorem segment_entry (T : Tensor K n) (hd : Disjoint L R) (z w : Covectors K n)
    (l : Cells n L) (r : Cells n R) :
    ∃ q : K[X], ∀ t, q.eval t =
      contracted T L R hd (fun i v => (1 - t) * z i v + t * w i v) l r := by
  have hp (i : I) (v : Fin (n i)) : ∃ p : K[X], ∀ t,
      p.eval t = weight L l (weight R r (fun j u => (1 - t) * z j u + t * w j u)) i v := by
    by_cases h : i ∈ L ∨ i ∈ R
    · refine ⟨Polynomial.C (weight L l (weight R r z) i v), ?_⟩
      intro t
      rw [eval_C]
      rcases h with h | h <;> simp [weight,h]
    · push Not at h
      refine ⟨(1 - X) * Polynomial.C (z i v) + X * Polynomial.C (w i v), fun t => ?_⟩
      simp only [eval_add,eval_mul,eval_sub,eval_one,eval_C,eval_X]
      simp [weight,h.1,h.2]
  choose p he using hp
  refine ⟨∑ a : Coord n, Polynomial.C (T a) * ∏ i, p i (a i), fun t => ?_⟩
  simp only [eval_finsetSum,eval_mul,eval_prod,eval_C,he,contracted,Matrix.of_apply]

/-- Two partial ranks can be attained using the same family of covectors. -/
theorem partialRank_joint [Infinite K] {T : Tensor K n} (hn : T ≠ 0)
    (hd : Disjoint L R) (hab : Disjoint A B) :
    ∃ z, (contracted T L R hd z).rank = partialRank T L R ∧
      (contracted T A B hab z).rank = partialRank T A B := by
  obtain ⟨x,_⟩ := Function.ne_iff.mp hn
  obtain ⟨z,hz⟩ := partialRank_attained T hd
  obtain ⟨w,hw⟩ := partialRank_attained T hab
  obtain ⟨a,b,he⟩ := rank_minor (contracted T L R hd z)
  let v (t : K) : Covectors K n := fun i u => (1 - t) * z i u + t * w i u
  have h₀ : v 0 = z := by funext i u; simp [v]
  have h₁ : v 1 = w := by funext i u; simp [v]
  let F (t : K) (_ : Cells n A) (_ : Cells n B) := contracted T L R hd (v t)
  have hd' (s : Cells n A) (t : Cells n B) : ((F 0 s t).submatrix a b).det ≠ 0 := by
    simpa only [F,h₀] using he
  obtain ⟨t,ht,hm⟩ := Grid.interpolate F (fun _ _ => segment_entry T hd z w) hd'
    (fun t => contracted T A B hab (v t)) (segment_entry T hab z w)
  rw [h₁,hw] at hm
  have hg := (contracted T L R hd (v t)).rank_submatrix_le a b
  have hh : ((contracted T L R hd (v t)).submatrix a b).det ≠ 0 :=
    ht (fun i => x i) (fun i => x i)
  rw [Matrix.rank_of_det_ne_zero hh,Fintype.card_fin,hz] at hg
  exact ⟨_,le_antisymm (rank_le_partialRank T hd _) hg,
    le_antisymm (rank_le_partialRank T hab _) hm⟩

private theorem slice_add (T : Tensor K n) (hd : Disjoint L R) (z : Covectors K n)
    (hl : k ∉ L) (hr : k ∉ R) (u v : Fin (n k) → K) :
    contracted T L R hd (Function.update z k (u + v)) =
      contracted T L R hd (Function.update z k u) + contracted T L R hd (Function.update z k v) := by
  ext l r
  simp only [contracted,Matrix.of_apply,Matrix.add_apply,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro x _
  let p (i : I) := weight L l (weight R r z) i (x i)
  have he (w : Fin (n k) → K) :
      (∏ i, weight L l (weight R r (Function.update z k w)) i (x i)) =
        w (x k) * ∏ i ∈ Finset.univ.erase k, p i := by
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ k)]
    congr 1
    · simp [weight,hl,hr]
    · apply Finset.prod_congr rfl
      intro i hi
      simp [p, weight, Function.update_of_ne (Finset.mem_erase.mp hi).1]
  rw [he,he,he,Pi.add_apply,add_mul,mul_add]

private theorem slice_columns (T : Tensor K n) (hd : Disjoint L R) (z : Covectors K n)
    (hl : k ∉ L) (hr : k ∉ R)
    (h : ∃ (a : Cells n L → K) (b : (Fin (n k) → K) → Cells n R → K),
      ∀ u l r, contracted T L R hd (Function.update z k u) l r = a l * b u r) :
    (contracted T L (insert k R) (Finset.disjoint_insert_right.mpr ⟨hl,hd⟩) z).rank ≤ 1 := by
  obtain ⟨a,b,h⟩ := h
  let point (y : Cells n (insert k R)) : Fin (n k) → K := fun v =>
    if v = y ⟨k,Finset.mem_insert_self ..⟩ then 1 else 0
  let restrict (y : Cells n (insert k R)) : Cells n R := fun i =>
    y ⟨i,Finset.mem_insert_of_mem i.property⟩
  let c (y : Cells n (insert k R)) := b (point y) (restrict y)
  suffices contracted T L (insert k R) (Finset.disjoint_insert_right.mpr ⟨hl,hd⟩) z =
      Matrix.vecMulVec a c by rw [this]; exact Matrix.rank_vecMulVec_le ..
  ext l y
  rw [Matrix.vecMulVec_apply,show c y = _ from rfl,← h]
  apply Finset.sum_congr rfl
  intro x _
  congr 1
  apply Finset.prod_congr rfl
  intro i _
  by_cases hi : i = k
  · subst i
    simp [weight,hl,hr,point]
  by_cases hj : i ∈ R <;> simp [weight,hi,hj,restrict]

/-- If i and j are not adjacent then they have no common neighbor k. -/
theorem no_common_neighbor [Infinite K] {T : Tensor K n}
    (hij : i ≠ j) (hi : k ≠ i) (hj : k ≠ j) (h : partialRank T {i} {j} ≤ 1) :
    partialRank T {i} {k} ≤ 1 ∨ partialRank T {j} {k} ≤ 1 := by
  have hd : Disjoint ({i} : Finset I) {j} := by simp [hij]
  have hl : k ∉ ({i} : Finset I) := by simpa
  have hr : k ∉ ({j} : Finset I) := by simpa
  have hL := Finset.disjoint_insert_right.mpr ⟨hl,hd⟩
  have hR := Finset.disjoint_insert_right.mpr ⟨hr,hd.symm⟩
  by_cases hn : T = 0
  · refine .inl ?_
    apply (partialRank_sound T (Finset.Subset.refl _) (by simp [Ne.symm hi])).trans
    rw [hn,cutRank_zero]
    exact Nat.zero_le 1
  obtain ⟨z,hs,ht⟩ := partialRank_joint hn hL hR
  let M (v : Fin (n k) → K) := contracted T {i} {j} hd (Function.update z k v)
  have hc := common_line M (fun _ => (rank_le_partialRank T hd _).trans h)
    (fun u v => ⟨u+v,slice_add T hd z hl hr u v⟩)
  rcases hc with hc | ⟨l,r,he⟩
  · left
    refine (partialRank_mono T hL (Finset.Subset.refl _) (by simp)).trans ?_
    rw [← hs]
    exact slice_columns T hd z hl hr hc
  · right
    refine (partialRank_mono T hR (Finset.Subset.refl _) (by simp)).trans ?_
    rw [← ht]
    refine slice_columns T hd.symm z hr hl ⟨r,l,fun u x y => ?_⟩
    rw [contracted_swap T hd,Matrix.transpose_apply,mul_comm]
    exact he u y x

/-- Reflexive closure of the graph of two-axis tests. -/
def SameComponent (T : Tensor K n) (i j : I) : Prop := i = j ∨ 2 ≤ partialRank T {i} {j}

theorem SameComponent.symm {T : Tensor K n} (h : SameComponent T i j) : SameComponent T j i := by
  rcases h with h | h
  · exact .inl h.symm
  · exact .inr (by rwa [partialRank_swap])

theorem SameComponent.trans [Infinite K] {T : Tensor K n}
    (h : SameComponent T i k) (g : SameComponent T k j) : SameComponent T i j := by
  rcases h with rfl | h
  · exact g
  rcases g with rfl | g
  · exact .inr h
  by_cases hi : k = i
  · exact .inr (hi ▸ g)
  by_cases hj : k = j
  · exact .inr (hj ▸ h)
  by_cases hij : i = j
  · exact .inl hij
  right
  by_contra! hn
  rw [partialRank_swap] at g
  rcases no_common_neighbor (T := T) hij hi hj (by omega) with hh | hh <;> omega

theorem sameComponent_equivalence [Infinite K] (T : Tensor K n) : Equivalence (SameComponent T) :=
  ⟨fun _ => .inl rfl,fun h => h.symm,fun h g => h.trans g⟩

end TTOrder
