module

public import TTOrder.Algebra.Module

/-! Ranks of the same block in isomorphic actions, in direct sums
and on character lines. The algebra itself is held fixed. -/

@[expose] public section
namespace TTOrder.Selection

open Matrix Module Frozen

variable {K U V M N ι κ : Type} [Field K] [AddCommGroup M] [Module K M]
  [AddCommGroup N] [Module K N] [Fintype U] [Fintype V]
  [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

noncomputable def testRank (b : Basis ι K M) (f : U → V → End K M) : ℕ :=
  (blocks fun i j => LinearMap.toMatrix b b (f i j)).rank

/-- Intertwining simultaneously for all coefficients preserves the test. -/
theorem equiv_rank (b : Basis ι K M) (c : Basis κ K N)
    (e : M ≃ₗ[K] N) (f : U → V → End K M) (g : U → V → End K N)
    (he : ∀ i j x, g i j (e x) = e (f i j x)) :
    testRank c g = testRank b f := by
  let P := LinearMap.toMatrix b c e.toLinearMap
  let Q := LinearMap.toMatrix c b e.symm.toLinearMap
  have h : Q * P = 1 := by
    unfold Q P
    rw [← LinearMap.toMatrix_comp]
    exact (congrArg (LinearMap.toMatrix b b)
      (show e.symm.toLinearMap ∘ₗ e.toLinearMap = LinearMap.id by ext; simp)).trans
      (LinearMap.toMatrix_id _)
  have hp := rank_mul_le_right Q P
  have hq := rank_mul_le_left Q P
  rw [h,rank_one] at hp hq
  have hm (i j) : LinearMap.toMatrix c c (g i j) =
      P * LinearMap.toMatrix b b (f i j) * Q := by
    unfold P Q
    rw [← LinearMap.toMatrix_comp,← LinearMap.toMatrix_comp]
    congr 1
    ext x
    simpa using he i j (e.symm x)
  unfold testRank
  simp only [hm]
  exact blocks_rank P Q (le_antisymm P.rank_le_card_width hp)
    (le_antisymm Q.rank_le_card_height hq) (fun i j => LinearMap.toMatrix b b (f i j))

theorem sum_rank {X Y : Type} [Fintype X] [Fintype Y]
    (P : Matrix U V K) (Q : Matrix X Y K) :
    (fromBlocks P 0 0 Q).rank = P.rank + Q.rank := by
  classical
  let b := Pi.basisFun K U
  let c := Pi.basisFun K V
  let d := Pi.basisFun K X
  let e := Pi.basisFun K Y
  let f := Matrix.toLin c b P
  let g := Matrix.toLin e d Q
  have he : LinearMap.toMatrix (c.prod e) (b.prod d) (f.prodMap g) = fromBlocks P 0 0 Q := by
    rw [LinearMap.toMatrix_prodMap]
    simp only [f,g,LinearMap.toMatrix_toLin]
  rw [← he,rank_eq_finrank_range_toLin _ (b.prod d) (c.prod e),
    toLin_toMatrix, LinearMap.range_prodMap, (Submodule.prodEquiv _ _).finrank_eq,
    finrank_prod, P.rank_eq_finrank_range_toLin b c,Q.rank_eq_finrank_range_toLin d e]

theorem prod_rank (b : Basis ι K M) (c : Basis κ K N)
    (f : U → V → End K M) (g : U → V → End K N) :
    testRank (b.prod c) (fun i j => (f i j).prodMap (g i j)) = testRank b f + testRank c g := by
  let P := blocks fun i j => LinearMap.toMatrix b b (f i j)
  let Q := blocks fun i j => LinearMap.toMatrix c c (g i j)
  let R := blocks fun i j => LinearMap.toMatrix (b.prod c) (b.prod c) ((f i j).prodMap (g i j))
  have he : reindex (Equiv.prodSumDistrib U ι κ) (Equiv.prodSumDistrib V ι κ) R =
      fromBlocks P 0 0 Q := by
    ext (i|i) (j|j) <;> simp only [R,LinearMap.toMatrix_prodMap] <;> rfl
  change R.rank = P.rank + Q.rank
  rw [← rank_reindex (Equiv.prodSumDistrib U ι κ) (Equiv.prodSumDistrib V ι κ),he,sum_rank]

omit [Fintype U] [Fintype V] in
theorem line_rank (f : U → V → K) :
    testRank (Basis.singleton PUnit K) (fun i j => Algebra.lmul K K (f i j)) =
      (Matrix.of f).rank := by
  let P := blocks fun i j => LinearMap.toMatrix (Basis.singleton PUnit K)
    (Basis.singleton PUnit K) (Algebra.lmul K K (f i j))
  have he : reindex (Equiv.prodPUnit U) (Equiv.prodPUnit V) P = Matrix.of f := by
    ext i j
    change LinearMap.toMatrix (Basis.singleton PUnit K) (Basis.singleton PUnit K)
      (Algebra.lmul K K (f i j)) PUnit.unit PUnit.unit = f i j
    simp [LinearMap.toMatrix_apply]
  rw [← he,rank_reindex]
  rfl

end TTOrder.Selection
