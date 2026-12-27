module

public import TTOrder.Algebra.Product.Factors
public import TTOrder.Cost.Oracle.Test
public import Mathlib.Algebra.Polynomial.Roots

/-! Product covectors separate matrices on the two outside groups.
An infinite field supplies one evaluation for a finite list of tests. -/

@[expose] public section
namespace TTOrder.Product

open Matrix

variable {I K : Type} [Fintype I] [DecidableEq I] [Field K] {n : I → ℕ}
  {C D : Finset I}

def vacant (n : I → ℕ) : Cells n ∅ := fun i => (Finset.notMem_empty _ i.property).elim

def observe (z : Covectors K n) (M : Matrix (Cells n C) (Cells n D) K) : K :=
  (leftWeights C ∅ z * M * (leftWeights D ∅ z).transpose) (vacant n) (vacant n)

omit [Fintype I] in
theorem observe_sub (z : Covectors K n) (M N : Matrix (Cells n C) (Cells n D) K) :
    observe z (M-N) = observe z M - observe z N := by
  simp only [observe, Matrix.mul_sub,Matrix.sub_mul,Matrix.sub_apply]

omit [Fintype I] in
theorem observe_coordinate (M : Matrix (Cells n C) (Cells n D) K)
    (hd : Disjoint C D) (a : Cells n C) (b : Cells n D) :
    observe (weight C a (weight D b 0)) M = M a b := by
  classical
  let z := weight C a (weight D b (0 : Covectors K n))
  have ha (u : Cells n C) : leftWeights C ∅ z (vacant n) u = (1 : Matrix _ _ K) a u := by
    rw [← leftWeights_self C (weight D b (0 : Covectors K n))]
    apply Finset.prod_congr rfl
    intro i _
    simp [weight,z]
  have hb (v : Cells n D) : leftWeights D ∅ z (vacant n) v = (1 : Matrix _ _ K) b v := by
    rw [← leftWeights_self D (0 : Covectors K n)]
    apply Finset.prod_congr rfl
    intro i _
    simp [weight,z,Finset.disjoint_right.mp hd i.property]
  change observe z M = _
  simp [observe,Matrix.mul_apply,ha,hb,Matrix.one_apply]

theorem observe_contract (T : Tensor K n) (hd : Disjoint C D) (z w : Covectors K n) :
    Oracle.scalar T (splice (C ∪ D) z w) = observe z (contracted T C D hd w) := by
  let q := splice (C ∪ D) z w
  have h₀ : Oracle.scalar T q = contracted T ∅ ∅ (by simp) q (vacant n) (vacant n) := by
    simp [Oracle.scalar,contracted,weight]
  have hv (S : Finset I) (hs : S ⊆ C ∪ D) : leftWeights S ∅ q = leftWeights S ∅ z := by
    ext u v
    apply Finset.prod_congr rfl
    intro i _
    simp [weight,q,splice,hs i.property]
  have he : contracted T C D hd q = contracted T C D hd w := by
    ext u v
    apply Finset.sum_congr rfl
    intro x _
    congr 1
    apply Finset.prod_congr rfl
    intro i _
    by_cases hc : i ∈ C <;> by_cases hd' : i ∈ D <;> simp [weight,q,splice,hc,hd']
  rw [h₀, contracted_enlarge T _ hd q (Finset.empty_subset _) (Finset.empty_subset _),
    hv _ Finset.subset_union_left,hv _ Finset.subset_union_right,he]
  rfl

open Polynomial

def blend (z w : Covectors K n) (t : K) : Covectors K n :=
  fun i v => (1-t)*z i v + t*w i v

omit [Fintype I] in
theorem observe_poly (z w : Covectors K n) (M : Matrix (Cells n C) (Cells n D) K) :
    ∃ p : K[X], ∀ t, p.eval t = observe (blend z w t) M := by
  let q (S : Finset I) (x : Cells n S) : K[X] := ∏ i : {i // i ∈ S},
    ((1-X)*Polynomial.C (z i (x i)) + X*Polynomial.C (w i (x i)))
  have h (S : Finset I) (x : Cells n S) (t : K) :
      (q S x).eval t = leftWeights S ∅ (blend z w t) (vacant n) x := by
    simp [q,eval_prod,leftWeights,weight,blend]
    apply Finset.prod_congr rfl
    intro i _
    rw [mul_comm (w _ _) t]
  refine ⟨∑ y, (∑ x, q C x * Polynomial.C (M x y)) * q D y, fun t => ?_⟩
  simp only [eval_finsetSum,eval_mul,h,eval_C,observe,Matrix.mul_apply,Matrix.transpose_apply]

omit [Fintype I] in
theorem simultaneous [Infinite K] {J : Type} [Fintype J] (hd : Disjoint C D)
    (M : J → Matrix (Cells n C) (Cells n D) K) (h : ∀ j, M j ≠ 0) :
    ∃ z : Covectors K n, ∀ j, observe z (M j) ≠ 0 := by
  classical
  suffices aux : ∀ S : Finset J, ∃ z : Covectors K n, ∀ j ∈ S, observe z (M j) ≠ 0 by
    simpa using aux Finset.univ
  intro S
  induction S using Finset.induction_on with
  | empty => exact ⟨0,by simp⟩
  | @insert j S _ ih =>
    obtain ⟨z,hz⟩ := ih
    obtain ⟨a,b,hab⟩ : ∃ a b, M j a b ≠ 0 := by
      by_contra! hn
      exact h j (Matrix.ext fun a b => hn a b)
    let w := weight C a (weight D b (0 : Covectors K n))
    choose p hp using fun i => observe_poly z w (M i)
    have he₀ : blend z w 0 = z := by funext x v; simp [blend]
    have he₁ : blend z w 1 = w := by funext x v; simp [blend]
    have hn : (∏ i ∈ insert j S, p i) ≠ 0 := by
      apply Finset.prod_ne_zero_iff.mpr
      intro i hi he
      rcases Finset.mem_insert.mp hi with rfl | hi
      · have ht := hp i 1
        rw [he,eval_zero,he₁,observe_coordinate _ hd] at ht
        exact hab ht.symm
      · apply hz i hi
        rw [← he₀, ← hp, he,eval_zero]
    obtain ⟨t,ht⟩ : ∃ t : K, (∏ i ∈ insert j S, p i).eval t ≠ 0 := by
      by_contra! ht
      exact hn (Polynomial.funext fun t => (ht t).trans eval_zero.symm)
    rw [eval_prod] at ht
    exact ⟨blend z w t, fun i hi => by rw [← hp]; exact Finset.prod_ne_zero_iff.mp ht i hi⟩

end TTOrder.Product
