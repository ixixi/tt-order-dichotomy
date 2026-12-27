module

public import TTOrder.Contraction
public import TTOrder.Walk

/-! Support projection for an arbitrary tensor. The rank witness can be evaluated
over an extension field. The resulting inequality holds over the original field. -/

@[expose] public section
namespace TTOrder

variable {I K : Type} [Fintype I] [DecidableEq I] [Field K]
  {n : I → ℕ} {T : Tensor K n} {X Y Z R P : Finset I}

open Submodule

omit [Fintype I] in
/-- If all row axes are retained, the left contraction is the identity. -/
theorem leftWeights_self (Y : Finset I) (z : Covectors K n) : leftWeights Y Y z = 1 := by
  ext l x
  rw [Matrix.one_apply, leftWeights, Matrix.of_apply]
  by_cases h : l = x
  · subst x
    rw [ite_eq_left rfl]
    exact Finset.prod_eq_one fun i _ => by simp [weight, i.property]
  · rw [ite_eq_right h]
    obtain ⟨i, hi⟩ := Function.ne_iff.mp h
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [weight, i.property, Ne.symm hi])

/-- Equal rank upgrades the inclusion of the contracted column space to equality. -/
theorem contraction_support (hd : Disjoint Y R) (z : Covectors K n)
    (he : (contracted T Y R hd z).rank = cutRank T Y) :
    span K (Set.range (contracted T Y R hd z).col) =
      span K (Set.range (flatten T Y).col) := by
  apply Submodule.eq_of_le_of_finrank_le
  · rw [← Matrix.range_mulVecLin, ← Matrix.range_mulVecLin,
      contracted_eq_mul T hd z (Finset.Subset.refl Y) hd, leftWeights_self, Matrix.one_mul,
      Matrix.mulVecLin_mul]
    exact LinearMap.range_comp_le_range _ _
  · rw [Matrix.finrank_span_range_col, Matrix.finrank_span_range_col, he]
    exact le_rfl

/-- Restricting a row on Y to a smaller set Z fixes the remaining Y-coordinates.
On the contracted side those fixed values become column coordinates. -/
theorem project_support (hd : Disjoint Y R) (z : Covectors K n)
    (he : (contracted T Y R hd z).rank = cutRank T Y) (hz : Z ⊆ Y)
    (hd' : Disjoint Z (R ∪ (Y \ Z))) :
    span K (Set.range (flatten T Z).col) ≤
      span K (Set.range (contracted T Z (R ∪ (Y \ Z)) hd' z).col) := by
  apply Submodule.span_le.mpr
  rintro _ ⟨b, rfl⟩
  let extend (a : Cells n Z) : Cells n Y := fun i =>
    if h : i.val ∈ Z then a ⟨i,h⟩ else b ⟨i,h⟩
  let restrict : OtherCells n Y := fun i => b ⟨i, fun hi => i.property (hz hi)⟩
  let shift (c : Cells n R) : Cells n (R ∪ (Y \ Z)) := fun i =>
    if h : i.val ∈ R then c ⟨i,h⟩ else
      b ⟨i, (Finset.mem_sdiff.mp ((Finset.mem_union.mp i.property).resolve_left h)).2⟩
  let f := LinearMap.funLeft K K extend
  have hcol : (flatten T Z).col b = f ((flatten T Y).col restrict) := by
    funext a
    change flatten T Z a b = flatten T Y (extend a) restrict
    simp only [flatten, Matrix.of_apply]
    congr 1
    funext i
    by_cases hi : i ∈ Z
    · simp [extend, hi, hz hi]
    · by_cases hy : i ∈ Y <;> simp [extend, restrict, hi, hy]
  rw [hcol]
  let W := span K (Set.range (contracted T Z (R ∪ (Y \ Z)) hd' z).col)
  change (flatten T Y).col restrict ∈ W.comap f
  refine (show span K (Set.range (flatten T Y).col) ≤ W.comap f from ?_)
    (Submodule.subset_span ⟨restrict,rfl⟩)
  rw [← contraction_support hd z he]
  apply Submodule.span_le.mpr
  rintro _ ⟨c,rfl⟩
  apply Submodule.mem_comap.mpr
  apply Submodule.subset_span
  refine ⟨shift c, ?_⟩
  funext a
  change contracted T Z (R ∪ (Y \ Z)) hd' z a (shift c) = contracted T Y R hd z (extend a) c
  simp only [contracted, Matrix.of_apply]
  apply Finset.sum_congr rfl
  intro x _
  congr 1
  apply Finset.prod_congr rfl
  intro i _
  by_cases hi : i ∈ Z
  · simp [weight, extend, hi, hz hi]
  by_cases hy : i ∈ Y
  · have hr := Finset.disjoint_left.mp hd hy
    simp [weight, extend, shift, hi, hy, hr]
  by_cases hr : i ∈ R <;> simp [weight, shift, hi, hy, hr]

/-- Projection lemma with a specified product evaluation as witness. -/
theorem project_rank (hy : Y ⊆ X) (hp : P ⊆ X) (z : Covectors K n)
    (he : (contracted T Y Xᶜ (disjoint_compl_right.mono_left hy) z).rank = cutRank T Y) :
    cutRank T (P ∩ Y) ≤ cutRank T P := by
  have hd : Disjoint P (Xᶜ ∪ (Y \ (P ∩ Y))) := by
    refine Finset.disjoint_union_right.mpr ⟨disjoint_compl_right.mono_left hp, ?_⟩
    exact Finset.disjoint_left.mpr fun _ hi hj =>
      (Finset.mem_sdiff.mp hj).2 (Finset.mem_inter.mpr ⟨hi,(Finset.mem_sdiff.mp hj).1⟩)
  have hz : P ∩ Y ⊆ P := Finset.inter_subset_left
  have h := Submodule.finrank_mono (project_support _ z he Finset.inter_subset_right
    (hd.mono_left hz))
  rw [Matrix.finrank_span_range_col, Matrix.finrank_span_range_col] at h
  exact h.trans (contracted_rank_le _ _ _ hz hd)


/-- Maximum over the chosen evaluation field. For generic ranks this field
must be large enough. In particular no equality with a formal rank is
assumed for evaluations in a small finite field. -/
noncomputable def evaluationRank (T : Tensor K n) (Y R : Finset I) (hd : Disjoint Y R) : ℕ :=
  sSup (Set.range fun z => (contracted T Y R hd z).rank)

theorem evaluationRank_attained (T : Tensor K n) (hd : Disjoint Y R) :
    ∃ z, (contracted T Y R hd z).rank = evaluationRank T Y R hd := by
  apply Nat.sSup_mem (Set.range_nonempty _)
  refine ⟨cutRank T Y, ?_⟩
  rintro _ ⟨z,rfl⟩
  exact contracted_rank_le T hd z (Finset.Subset.refl _) hd

variable {F : Type} [Field F] {J : Finset I} {b : ℕ} {w : List I}

theorem project_rank_map (φ : K →+* F) (hy : Y ⊆ X) (hp : P ⊆ X)
    (he : evaluationRank (fun a => φ (T a)) Y Xᶜ (disjoint_compl_right.mono_left hy)
      = cutRank T Y) : cutRank T (P ∩ Y) ≤ cutRank T P := by
  obtain ⟨z,hz⟩ := evaluationRank_attained (fun a => φ (T a)) (disjoint_compl_right.mono_left hy)
  have h := project_rank hy hp z (hz.trans (he.trans (cutRank_map T Y φ).symm))
  rwa [cutRank_map, cutRank_map] at h

theorem project_walk (φ : K →+* F) (hj : J ⊆ Y) (hy : Y ⊆ X)
    (he : evaluationRank (fun a => φ (T a)) Y Xᶜ (disjoint_compl_right.mono_left hy)
      = cutRank T Y) (h : Walk (cutRank T) b J X w) :
    Walk (cutRank T) b J Y (w.filter (· ∈ Y)) :=
  walk_project h hj hy (fun _ _ hp => project_rank_map φ hy hp he)

/-- A single deleted axis can be appended to any path to the smaller cut. -/
theorem single_axis_projection (φ : K →+* F) (hj : J ⊆ Y) {i : I} (hi : i ∉ Y)
    (hx : cutRank T (insert i Y) ≤ b)
    (he : evaluationRank (fun a => φ (T a)) Y (insert i Y)ᶜ
      (disjoint_compl_right.mono_left (Finset.subset_insert _ _)) = cutRank T Y) :
    Reach (cutRank T) b J (insert i Y) ↔ Reach (cutRank T) b J Y := by
  constructor
  · rintro ⟨w,h⟩
    exact ⟨_, project_walk φ hj (Finset.subset_insert _ _) he h⟩
  · rintro ⟨w,h⟩
    refine ⟨w ++ [i], walk_append h ⟨Finset.subset_insert _ _, by simp, ?_, ?_⟩⟩
    · ext j
      by_cases hji : j = i
      · subst j; simp [hi]
      simp [hji]
    · intro t ht
      have hy : cutRank T Y ≤ b := h.last ▸ h.2.2.2 w.length le_rfl
      cases t with
      | zero => simpa [cutAt] using hy
      | succ t => simpa [cutAt] using hx

end TTOrder
