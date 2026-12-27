module

public import TTOrder.Upper.Endpoints
public import Mathlib.LinearAlgebra.Matrix.Polynomial
public import Mathlib.Algebra.Polynomial.Roots

/-! One step of scalar specialization for threshold tests. The number of
candidate field elements is controlled by the threshold, even when the
rank over the extension field is much larger. -/

@[expose] public section
namespace TTOrder.Oracle

open Polynomial Matrix

variable {K m p : Type} [Field K] {j : ℕ}

theorem minor_iff [Fintype m] [Fintype p] (M : Matrix m p K) :
    j ≤ M.rank ↔ ∃ (r : Fin j → m) (c : Fin j → p), (M.submatrix r c).det ≠ 0 := by
  constructor
  · intro hj
    obtain ⟨f,_,_,hf⟩ := row_basis M
    let B := M.submatrix (f ∘ Fin.castLE hj) id
    have hr : B.transpose.rank = j := by
      rw [rank_transpose, LinearIndependent.rank_matrix (M := B)
        (hf.comp _ (Fin.castLE_injective hj)), Fintype.card_fin]
    obtain ⟨g,_,_,hg⟩ := row_basis B.transpose
    let e := finCongr hr.symm
    refine ⟨f ∘ Fin.castLE hj,g ∘ e,?_⟩
    have h : LinearIndependent K (M.submatrix (f ∘ Fin.castLE hj) (g ∘ e)).transpose.row :=
      hg.comp e e.injective
    rw [← det_transpose]
    exact ((isUnit_iff_isUnit_det _).mp (linearIndependent_row_iff_isUnit.mp h)).ne_zero
  · rintro ⟨r,c,hd⟩
    simpa only [rank_of_det_ne_zero hd, Fintype.card_fin] using M.rank_submatrix_le r c

theorem specialize_det (M : K → Matrix (Fin j) (Fin j) K)
    (h : ∀ u v, ∃ a b, ∀ t, M t u v = t * a + b)
    {t₀ : K} (hn : (M t₀).det ≠ 0) {S : Finset K} (hs : j < S.card) :
    ∃ t ∈ S, (M t).det ≠ 0 := by
  choose a b he using h
  let A := Matrix.of a
  let B := Matrix.of b
  let f := ((X : K[X]) • A.map C + B.map C).det
  have hd : f.natDegree ≤ j := by simpa using natDegree_det_X_add_C_le A B
  have hf (t : K) : f.eval t = (M t).det := by
    change evalRingHom t ((X : K[X]) • A.map C + B.map C).det = _
    rw [RingHom.map_det]
    congr 1
    ext u v
    simp [RingHom.mapMatrix_apply,A,B,he]
    exact mul_comm _ _
  have hne : f ≠ 0 := by
    intro e
    exact hn ((hf t₀).symm.trans (by rw [e,eval_zero]))
  by_contra! hbad
  apply hs.not_ge
  apply le_trans _ hd
  apply card_le_degree_of_subset_roots
  intro t ht
  exact (mem_roots hne).mpr (show f.eval t = 0 by rw [hf, hbad _ ht])

variable {I : Type} [DecidableEq I] [Fintype I] {n : I → ℕ} {L R : Finset I}

abbrev Slot (n : I → ℕ) := Σ i : I, Fin (n i)

def setScalar (z : Covectors K n) (s : Slot n) (t : K) : Covectors K n :=
  fun i x => if (⟨i,x⟩ : Slot n) = s then t else z i x

omit [Fintype I] [Field K] in
theorem setScalar_self (z : Covectors K n) (s : Slot n) :
    setScalar z s (z s.1 s.2) = z := by
  funext i x
  unfold setScalar
  split
  · subst s; rfl
  · rfl

theorem affine_entry (T : Tensor K n) (hd : Disjoint L R) (z : Covectors K n)
    (s : Slot n) (u : Cells n L) (v : Cells n R) :
    ∃ a b : K, ∀ t, contracted T L R hd (setScalar z s t) u v = t * a + b := by
  let g (x : Coord n) (t : K) (i : I) :=
    weight L u (weight R v (setScalar z s t)) i (x i)
  have h (x : Coord n) : ∃ a b, ∀ t, T x * ∏ i, g x t i = t * a + b := by
    let rest := ∏ i ∈ Finset.univ.erase s.1, g x 0 i
    have e (t : K) : (∏ i, g x t i) = g x t s.1 * rest := by
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ s.1)]
      congr 1
      apply Finset.prod_congr rfl
      intro i hi
      have hne : (⟨i,x i⟩ : Slot n) ≠ s := fun h =>
        (Finset.mem_erase.mp hi).1 (congrArg Sigma.fst h)
      simp [g, weight,setScalar,hne]
    by_cases hc : s.1 ∉ L ∧ s.1 ∉ R ∧ (⟨s.1,x s.1⟩ : Slot n) = s
    · refine ⟨T x * rest,0,fun t => ?_⟩
      rw [e, add_zero, mul_left_comm]
      simp [g, weight,setScalar,hc.1,hc.2.1,hc.2.2]
    · refine ⟨0,T x * (g x 0 s.1 * rest),fun t => ?_⟩
      rw [e, mul_zero, zero_add]
      by_cases hl : s.1 ∈ L
      · simp [g,weight,hl]
      by_cases hr : s.1 ∈ R
      · simp [g,weight,hr]
      have hne : (⟨s.1,x s.1⟩ : Slot n) ≠ s := fun h => hc ⟨hl,hr,h⟩
      simp [g,weight,setScalar,hne]
  choose a b he using h
  refine ⟨∑ x, a x, ∑ x, b x,fun t => ?_⟩
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun x _ => he x t)

end TTOrder.Oracle
