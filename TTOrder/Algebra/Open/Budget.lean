module

public import TTOrder.Algebra.Open.Compression
public import TTOrder.Algebra.Product.Split

/-! A family of split blocks contributes one diagonal perturbation per
block, even when the cut splits the two outside groups as well. -/

@[expose] public section
namespace TTOrder.Product.Pivot

open Matrix

variable {I K : Type} [Fintype I] [DecidableEq I] [Field K] {n : I → ℕ}
  {T : Tensor K n} {C D S B E : Finset I} {k : ℕ} {J : Type} [Fintype J]

variable (p : Pivot T C D k)

theorem off_diagonal (hb : Tight T C D k B) (he : Disjoint B E)
    (S : Finset I) (z w : Covectors K n) :
    p.F (splice S (splice B z p.base) (splice E w p.base)) =
      p.factor B (splice S z p.base) * p.factor E (splice S p.base w) := by
  have h₁ : splice S (splice B z p.base) (splice E w p.base) =
      splice B (splice S z p.base) (splice E (splice S p.base w) p.base) := by
    funext i
    by_cases hi : i ∈ B
    · by_cases hs : i ∈ S <;> simp [splice,hi,hs,Finset.disjoint_left.mp he hi]
    · by_cases hs : i ∈ S <;> by_cases hj : i ∈ E <;> simp [splice,hi,hs,hj]
  have h₂ : splice B p.base (splice E (splice S p.base w) p.base) =
      splice E (splice S p.base w) p.base := by
    funext i
    by_cases hi : i ∈ B
    · simp [splice,hi,Finset.disjoint_left.mp he hi]
    · simp [splice,hi]
  rw [h₁,p.isolate hb,h₂]
  rfl

theorem same_block (S B : Finset I) (z w : Covectors K n) :
    p.F (splice S (splice B z p.base) (splice B w p.base)) =
      p.factor B (splice S z w) := by
  unfold factor
  congr 1
  funext i
  by_cases hs : i ∈ S <;> by_cases hb : i ∈ B <;> simp [splice,hs,hb]

include p in
/-- The cardinality estimate does not require that k or the new cut rank
be at most four. The cut S is arbitrary. -/
theorem open_budget [Infinite K] (hk : 0 < k) (hc : cutRank T C ≤ k)
    (hd : cutRank T D ≤ k) (B : J → Finset I) (hb : ∀ j, Tight T C D k (B j))
    (hp : Pairwise fun i j => Disjoint (B i) (B j))
    (hr : ∀ j, k < cutRank T (C ∪ (B j ∩ S))) :
    Fintype.card J + 2 ≤ cutRank T S + k := by
  have : Nonempty (Fin k) := ⟨⟨0,hk⟩⟩
  choose z w hg using fun j => p.residual hc hd (hb j) (hr j)
  let x : Option J → Covectors K n := fun j => j.elim p.base (fun i => splice (B i) (z i) p.base)
  let y : Option J → Covectors K n := fun j => j.elim p.base (fun i => splice (B i) (w i) p.base)
  let H := fun i j => p.F (splice S (x i) (y j))
  have h₀ : H none none = 1 := by change p.F (splice S p.base p.base) = _; simp
  have h₁ (i : J) : H (some i) none = p.factor (B i) (splice S (z i) p.base) := by
    simpa only [H,x,y,Option.elim,splice_self] using p.same_block S (B i) (z i) p.base
  have h₂ (j : J) : H none (some j) = p.factor (B j) (splice S p.base (w j)) := by
    simpa only [H,x,y,Option.elim,splice_self] using p.same_block S (B j) p.base (w j)
  let R : Option J → Matrix (Fin k) (Fin k) K := fun j =>
    j.elim 1 (fun i => H (some i) (some i) - H (some i) none * H none (some i))
  have hn : ∀ j, R j ≠ 0 := by
    rintro (_ | i)
    · exact one_ne_zero
    · change H (some i) (some i) - H (some i) none * H none (some i) ≠ 0
      rw [h₁,h₂,show H (some i) (some i) = _ from p.same_block S (B i) (z i) (w i)]
      exact hg i
  obtain ⟨u,hu⟩ := p.value_family R hn
  let M := Matrix.of fun i j => p.value u (H i j)
  let N := Matrix.of fun i j => p.value u (H i none * H none j)
  have hi : M none none ≠ 0 := by
    rw [show M none none = p.value u (H none none) from rfl,h₀]
    exact hu none
  have hm : M.rank ≤ cutRank T S := p.value_rank hc hd S u x y
  have ht : N.rank ≤ k := p.background_rank u (fun i => H i none) (H none)
  refine le_trans (perturbed_diagonal_bound M N hi ?_ ?_ ?_ ?_) (Nat.add_le_add hm ht)
  · intro i
    simp only [M,N,of_apply,h₀,Matrix.mul_one]
  · intro j
    simp only [M,N,of_apply,h₀,Matrix.one_mul]
  · intro i j hij
    have e : H (some i) (some j) = H (some i) none * H none (some j) := by
      rw [h₁,h₂]
      exact p.off_diagonal (hb i) (hp hij) S (z i) (w j)
    exact congrArg (p.value u) e
  · intro j
    apply sub_ne_zero.mp
    unfold M N
    simp only [of_apply,← p.value_sub]
    exact hu (some j)

end TTOrder.Product.Pivot
