module

public import TTOrder.Cost.Auxiliary.Entries
public import TTOrder.Cost.Auxiliary.Sweep

/-! Size and sweep costs of the size-three tests. The inputs are a
compressed train, the selected pivot and an action. The charge counts
candidate rows, including those discarded during basis selection.
It does not count bit operations. -/

@[expose] public section
namespace TTOrder.Auxiliary.Compressed

open Product Selection Oracle.Cut

variable {I K : Type} [Fintype I] [DecidableEq I] [Field K] {n : I → ℕ}
  {C D : Finset I} {k : ℕ} {A : Subalgebra K (Matrix (Fin k) (Fin k) K)}
  {w : List I} (R : Train K n w 1) (P : Pivot R.eval C D k)
  {H F : Finset (Finset I)} {B : Finset I} {W M : ℕ}

omit [Fintype I] [DecidableEq I] in
theorem channels_pos (t : Three K A) : 0 < k*k := by
  have he := A.toSubmodule.finrank_le
  rw [Subalgebra.finrank_toSubmodule,Module.finrank_matrix,Module.finrank_self,
    Nat.mul_one,Fintype.card_fin] at he
  cases t with
  | regular h => omega
  | plus _ h => omega

theorem width (B : Finset I) (t : Three K A) (hw : R.Bounded W) :
    (build R P B t).Bounded (max 3 (k*k*W)) :=
  Batch.bounded _ _ R (channels_pos t) hw

theorem slots (B : Finset I) (t : Three K A) (hd : ∀ i ∈ w, 0 < n i) :
    (Encoding.coefficients (build R P B t)).length ≤
      2 * (k*k)^2 * (Encoding.coefficients R).length + (9*(k*k) + 9) :=
  Batch.slots _ _ R (channels_pos t) hd

/-- Each contraction weight reads a single pivot-base entry or
a coordinate of a unit vector. -/
theorem weight_value (B : Finset I) (a : Fin (k*k)) (i : I)
    (u : Fin (n i+1)) (v : Fin (n i)) :
    let x := weights P B a i u v
    x = 0 ∨ x = 1 ∨ x = P.base i v := by
  simp only [weights,weight,splice,Placement.rest,Function.update_self]
  cases finSuccEquiv (n i) u <;> simp only [Option.elim] <;> split_ifs <;> simp
  tauto

/-- From the pivot base and the endpoint coefficients, list the dot
products for the new train and bound their total additions and
multiplications. The pivot and the action are inputs to this step. -/
theorem assembly (B : Finset I) (t : Three K A) (hw : w ≠ []) (hk : k ≤ 4)
    (hd : ∀ i ∈ w, 0 < n i ∧ n i ≤ M) :
    let l := Encoding.coefficients R
    let out := Encoding.coefficients (build R P B t)
    ∃ r : Fin out.length → ℕ, (∀ j, Batch.Summands (weights P B) (output P t) l M out[j] (r j)) ∧
      ∑ j, 2 * r j ≤ (512 * l.length + 153) * (2*M) := by
  have hk' : k*k ≤ 16 := Nat.mul_le_mul hk hk
  obtain ⟨r,hr,hs⟩ := Batch.assembly (weights P B) (output P t) R hw (channels_pos t) hd
  exact ⟨r,hr,hs.trans (Nat.mul_le_mul_right _ (Nat.add_le_add
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left hk' 2))) (by omega)))⟩

/-- The query tree reads only the train's layers, through capped cut sweeps. -/
noncomputable def test (B : Finset I) (t : Three K A) : Option (List I) × ℕ :=
  let r := play (build R P B t) (query B)
  (r.1.map decode,r.2)

theorem test_eq (hf : UniformFamily P.V H F A) (hb : B ∈ F)
    (t : Three K A) (hn : w.Nodup) (ha : w.toFinset = Finset.univ) :
    (test R P B t).1 = run hf B t := by
  simp only [test,play_eq _ (Batch.ordered hn) (Batch.full ha),eval R P hf hb t hn ha,run,search]

theorem trial_cost (hf : UniformFamily P.V H F A) (hb : B ∈ F)
    (t : Three K A) (hn : w.Nodup) (ha : w.toFinset = Finset.univ)
    (hw : R.Bounded W) (hd : ∀ i ∈ w, n i ≤ M) :
    (test R P B t).2 ≤ (B.card^4+1) *
      (5 * capWork (w.length+2) (max 3 (M+1)) (max 3 (k*k*W)) 5) := by
  have h := play_cost (build R P B t) (Batch.ordered hn) (Batch.full ha)
    (fun i hi => (width R P B t hw i hi).2) (Batch.dims hd)
    (by omega) (by omega) (query B)
  rw [eval R P hf hb t hn ha,Batch.length] at h
  exact h.trans (Nat.mul_le_mul_right _ (solve_three hf B t).2.2)

/-- An explicit polynomial upper bound in the length of the original
input. Only the scalar count, and not scalar bit lengths, is charged
for forming the new cores. -/
def budget (N : ℕ) := (N^4+1) * (5 * capWork (N+2) (N+3) (16*N+3) 5)

theorem solve (c : Encoding.Code K) (hf : UniformFamily P.V H F A) (hb : B ∈ F)
    (t : Three K A) (hn : w.Nodup) (ha : w.toFinset = Finset.univ)
    (hd : ∀ i, 0 < n i) (hw : ∀ j ≤ w.length, 0 < R.bond j) (hk : k ≤ 4) :
    let N := (Encoding.encode c R).length
    let U := build R P B t
    let out := test R P B t
    U.eval = tensor (value hf B t) ∧ U.Bounded (16*N+3) ∧
    (Encoding.coefficients U).length ≤ 512*N + 153 ∧
    (∀ u, out.1 = some u → Internal hf B t.kind u) ∧
    (out.1 = none ↔ ¬ Viable hf B t.kind) ∧
    tests hf B t ≤ B.card^4+1 ∧ out.2 ≤ budget N := by
  let N := (Encoding.encode c R).length
  obtain ⟨hi,hdim,_,hwi,_⟩ := Encoding.train_bounds c R hn ha hd hw
  have hk' : k*k ≤ 16 := Nat.mul_le_mul hk hk
  have hu : max 3 (k*k*N) ≤ 16*N+3 := by
    have := Nat.mul_le_mul_right N hk'
    omega
  have hlen : w.length ≤ N := by
    have h := List.toFinset_card_of_nodup hn
    rw [ha,Finset.card_univ] at h
    exact h.symm.trans_le hi
  have hB : B.card ≤ N := (Finset.card_le_univ B).trans hi
  obtain ⟨hs,hf',ht⟩ := solve_three hf B t
  dsimp only
  rw [test_eq R P hf hb t hn ha]
  refine ⟨eval R P hf hb t hn ha,?_,?_,hs,hf',ht,?_⟩
  · intro j hj
    have h := width R P B t hwi j hj
    exact ⟨h.1,h.2.trans hu⟩
  · refine (slots R P B t (fun i _ => hd i)).trans (Nat.add_le_add ?_ ?_)
    · exact Nat.mul_le_mul (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left hk' 2))
        (Encoding.entries_le_bits c R)
    · omega
  · refine (trial_cost R P hf hb t hn ha hwi (fun i _ => hdim i)).trans ?_
    change (B.card^4+1) * (5 * capWork (w.length+2) (max 3 (N+1)) (max 3 (k*k*N)) 5) ≤ budget N
    have hm : max 3 (N+1) ≤ N+3 := by omega
    unfold budget capWork
    exact Nat.mul_le_mul (Nat.add_le_add_right (Nat.pow_le_pow_left hB 4) 1)
      (Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.add_le_add_right hlen _)
        (Nat.mul_le_mul (Nat.pow_le_pow_left hm _) (Nat.mul_le_mul_left _
          (Nat.pow_le_pow_left hu _)))))

end TTOrder.Auxiliary.Compressed
