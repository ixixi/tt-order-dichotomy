module

public import TTOrder.Cost.Oracle.Scalar

/-! A finite grid detects every prescribed minor size strictly below the
size of its alphabet. The comparison works over any extension field. -/

@[expose] public section
namespace TTOrder

variable {I K F : Type} [Fintype I] [DecidableEq I] [Field K] [Field F]
  {n : I → ℕ} {L R : Finset I} {j : ℕ}

namespace Oracle

theorem specialize_minor (T : Tensor K n) (hd : Disjoint L R)
    (r : Fin j → Cells n L) (c : Fin j → Cells n R) {S : Finset K} (hs : j < S.card)
    {z : Covectors K n} (hn : ((contracted T L R hd z).submatrix r c).det ≠ 0) :
    ∃ w : Covectors K n, (∀ i v, w i v ∈ S) ∧
      ((contracted T L R hd w).submatrix r c).det ≠ 0 := by
  suffices aux : ∀ U : Finset (Slot n), ∃ w : Covectors K n,
      (∀ u ∈ U, w u.1 u.2 ∈ S) ∧ ((contracted T L R hd w).submatrix r c).det ≠ 0 by
    obtain ⟨w,hw,h⟩ := aux Finset.univ
    exact ⟨w,fun i v => hw ⟨i,v⟩ (Finset.mem_univ _),h⟩
  intro U
  induction U using Finset.induction_on with
  | empty => exact ⟨z, by simp, hn⟩
  | @insert s U hsu ih =>
    obtain ⟨w,hw,he⟩ := ih
    let M := fun t => (contracted T L R hd (setScalar w s t)).submatrix r c
    have he' : (M (w s.1 s.2)).det ≠ 0 := by simpa only [M,setScalar_self] using he
    obtain ⟨t,ht,hnt⟩ := specialize_det M
      (fun u v => affine_entry T hd w s (r u) (c v)) he' hs
    refine ⟨setScalar w s t,?_,hnt⟩
    intro u hu
    rcases Finset.mem_insert.mp hu with rfl | h
    · simpa only [setScalar,ite_true] using ht
    · have hne : u ≠ s := fun e => hsu (e ▸ h)
      simpa only [setScalar,ite_eq_right hne] using hw u h

theorem grid_threshold (T : Tensor K n) (hd : Disjoint L R) {S : Finset K} (hs : j < S.card) :
    j ≤ partialRank T L R ↔ ∃ w : Covectors K n, (∀ i v, w i v ∈ S) ∧
      ∃ (r : Fin j → Cells n L) (c : Fin j → Cells n R),
      ((contracted T L R hd w).submatrix r c).det ≠ 0 := by
  constructor
  · intro hj
    obtain ⟨z,hz⟩ := partialRank_attained T hd
    obtain ⟨r,c,he⟩ := (minor_iff _).mp (hj.trans_eq hz.symm)
    obtain ⟨w,hw,hne⟩ := specialize_minor T hd r c hs he
    exact ⟨w,hw,r,c,hne⟩
  · rintro ⟨w,_,r,c,hne⟩
    exact ((minor_iff _).mpr ⟨r,c,hne⟩).trans (rank_le_partialRank T hd w)

theorem contracted_map (φ : K →+* F) (T : Tensor K n) (hd : Disjoint L R)
    (z : Covectors K n) :
    contracted (fun a => φ (T a)) L R hd (fun i v => φ (z i v)) =
      (contracted T L R hd z).map φ := by
  ext l r
  simp only [contracted,Matrix.of_apply,Matrix.map_apply,map_sum,map_mul,map_prod]
  apply Finset.sum_congr rfl
  intro a _
  congr 1
  apply Finset.prod_congr rfl
  intro i _
  by_cases hi : i ∈ L <;> by_cases hj : i ∈ R <;> simp [weight,hi,hj,apply_ite φ]

end Oracle

open Oracle

theorem partialRank_map_le (φ : K →+* F) (T : Tensor K n) (hd : Disjoint L R) :
    partialRank T L R ≤ partialRank (fun a => φ (T a)) L R := by
  obtain ⟨z,hz⟩ := partialRank_attained T hd
  have h := rank_le_partialRank (fun a => φ (T a)) hd (fun i v => φ (z i v))
  rwa [contracted_map, matrix_rank_map, hz] at h

theorem generic_threshold (φ : K →+* F) (T : Tensor K n) (hd : Disjoint L R)
    {S : Finset K} (hs : j < S.card) :
    j ≤ partialRank (fun a => φ (T a)) L R ↔ j ≤ partialRank T L R := by
  classical
  refine ⟨fun h => ?_,fun h => h.trans (partialRank_map_le φ T hd)⟩
  have hc : j < (S.image φ).card := by rwa [Finset.card_image_of_injective _ φ.injective]
  obtain ⟨w,hw,r,c,hm⟩ := (grid_threshold _ hd hc).mp h
  have ex (i : I) (v : Fin (n i)) : ∃ x, φ x = w i v := by
    obtain ⟨x,_,he⟩ := Finset.mem_image.mp (hw i v)
    exact ⟨x,he⟩
  choose z hz using ex
  have heq : w = fun i v => φ (z i v) := (funext fun i => funext (hz i)).symm
  have hj := (minor_iff _).mpr ⟨r,c,hm⟩
  rw [heq, contracted_map, matrix_rank_map] at hj
  exact hj.trans (rank_le_partialRank T hd z)

end TTOrder
