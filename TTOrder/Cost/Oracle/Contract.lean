module

public import TTOrder.Cost.Oracle.Test
public import TTOrder.Train

/-! Evaluate a product covector directly on a train. Each layer sees only
its physical covector and the next boundary vector. -/

@[expose] public section
namespace TTOrder

variable {I K : Type} [DecidableEq I] [Field K] {n : I → ℕ}
  {p : ℕ} {w : List I}

def deltaAt {i : I} (v : Fin (n i)) : Fin (n i) → K :=
  fun x => if x = v then 1 else 0

namespace Train

def weighted (z : Covectors K n) :
    {w : List I} → {p : ℕ} → Train K n w p → Matrix (Fin p) (Fin 1) K
  | _, _, .nil => 1
  | _, _, .cons (i := i) G C => (∑ v, z i v • G v) * C.weighted z

omit [DecidableEq I] in
theorem weighted_congr (C : Train K n w p) {z u : Covectors K n} (h : ∀ i ∈ w, z i = u i) :
    C.weighted z = C.weighted u := by
  induction C with
  | nil => rfl
  | @cons i v s t G C ih =>
    rw [weighted,weighted,h i List.mem_cons_self,ih (fun j hj => h j (List.mem_cons_of_mem _ hj))]

omit [DecidableEq I] in
theorem weighted_delta (C : Train K n w p) (x : Coord n) :
    C.weighted (fun i => deltaAt (n := n) (i := i) (x i)) = C.run x := by
  induction C with
  | nil => rfl
  | @cons i v s t G C ih =>
    rw [weighted,run,ih]
    simp [deltaAt,ite_smul]

theorem weighted_expand (C : Train K n w p) (z : Covectors K n)
    (hn : w.Nodup) {i : I} (hi : i ∈ w) :
    C.weighted z = ∑ v, z i v • C.weighted
      (Function.update z i (deltaAt (n := n) (i := i) v)) := by
  induction C with
  | nil => simp at hi
  | @cons j w s t G C ih =>
    obtain ⟨hj,hw⟩ := List.nodup_cons.mp hn
    rcases List.mem_cons.mp hi with rfl | h
    · rw [weighted, Matrix.sum_mul]
      apply Finset.sum_congr rfl
      intro v _
      rw [weighted, Function.update_self, Matrix.smul_mul]
      have e : C.weighted (Function.update z i (deltaAt (n := n) (i := i) v)) = C.weighted z :=
        C.weighted_congr (fun k hk =>
          Function.update_of_ne (by rintro rfl; contradiction) _ _)
      simp [e,deltaAt,ite_smul]
    · have hne : j ≠ i := by rintro rfl; contradiction
      rw [weighted, ih hw h, Matrix.mul_sum]
      apply Finset.sum_congr rfl
      intro v _
      rw [weighted, Function.update_of_ne hne, Matrix.mul_smul]

end Train

namespace Oracle

variable [Fintype I]

theorem scalar_expand (T : Tensor K n) (z : Covectors K n) (i : I) :
    scalar T z = ∑ v, z i v * scalar T (Function.update z i (deltaAt (n := n) (i := i) v)) := by
  unfold scalar
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm (s := Finset.univ (α := Fin (n i)))]
  apply Finset.sum_congr rfl
  intro x _
  rw [Finset.sum_eq_single (x i)]
  · rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), mul_left_comm]
    congr 1
    rw [← Finset.mul_prod_erase _ (fun k => Function.update z i
      (deltaAt (n := n) (i := i) (x i)) k (x k)) (Finset.mem_univ i)]
    simp only [Function.update_self,deltaAt,ite_true,one_mul]
    congr 1
    apply Finset.prod_congr rfl
    intro k hk
    rw [Function.update_of_ne (Finset.mem_erase.mp hk).1]
  · intro v _ hv
    have he := Finset.prod_eq_zero (f := fun k =>
      Function.update z i (deltaAt (n := n) (i := i) v) k (x k))
      (Finset.mem_univ i) (by simp [deltaAt,hv.symm])
    rw [he,mul_zero,mul_zero]
  · simp

theorem weighted_eval (C : Train K n w 1) (hn : w.Nodup)
    (hall : w.toFinset = Finset.univ) (z : Covectors K n) :
    C.weighted z 0 0 = scalar C.eval z := by
  suffices aux : ∀ S : Finset I, ∀ u : Covectors K n,
      (∀ i ∉ S, ∃ v, u i = deltaAt (n := n) (i := i) v) →
      C.weighted u 0 0 = scalar C.eval u by
    exact aux Finset.univ z (by simp)
  intro S
  induction S using Finset.induction_on with
  | empty =>
    intro u hu
    choose x hx using fun i => hu i (Finset.notMem_empty _)
    rw [funext hx,Train.weighted_delta,scalar,Finset.sum_eq_single x]
    · simp [deltaAt,Train.eval]
    · intro y _ hne
      obtain ⟨i,hi⟩ := Function.ne_iff.mp hne
      apply mul_eq_zero_of_right
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [deltaAt,hi])
    · simp
  | @insert i S hi ih =>
    intro u hu
    have hm : i ∈ w := List.mem_toFinset.mp (hall.symm ▸ Finset.mem_univ _)
    rw [C.weighted_expand u hn hm, Matrix.sum_apply,scalar_expand C.eval u i]
    apply Finset.sum_congr rfl
    intro v _
    rw [Matrix.smul_apply,smul_eq_mul,ih]
    intro k hk
    by_cases he : k = i
    · subst k; exact ⟨v,Function.update_self ..⟩
    · rw [Function.update_of_ne he]
      exact hu k (by simp [he,hk])

end Oracle
end TTOrder
