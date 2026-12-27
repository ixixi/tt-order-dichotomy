module

public import TTOrder.Cost.Elimination.Candidates

/-! Compressed rank tests with explicit pivot selection. The charge
counts the field operations and zero tests in the elimination scans.
Expansion of candidates, label handling, and arithmetic on bit strings
are separate from these charges. -/

@[expose] public section
namespace TTOrder.Elimination

open Oracle Encoding Height Finset

variable {K F : Type} [Field K] [DecidableEq K] [Field F]
  {c : Code K} {X : Input K} {s : Bits} {j : ℕ}

/-- A uniform bound on all pivot scans of one rank test. -/
def testCost (j N g : ℕ) :=
  N * cost ((N*g+1)^j * maxRank j N) (maxRank j N)

/-- Every decoded input, with any grid strictly larger than the minor
size. The same sweep works after extending the field. -/
theorem on_bits (r : Reader c) (h : Input.decode r s = some X) (φ : K →+* F)
    {L R : Finset (Fin X.d)} (hd : Disjoint L R) {S : Finset K} (hs : j < S.card) :
    let result := sweepRows (menu X.n j L R S) X.train
    (j ≤ partialRank (fun x => φ (X.eval x)) L R ↔
      ∃ x ∈ result.1, readout K j x.1 ≠ 0) ∧
    result.2 ≤ testCost j s.length S.card ∧
    ∀ x ∈ result.1, readout K j x.1 ≠ 0 →
      ∃ p : Product.Pivot X.eval L R j, Thin j p.base ∧ x.2 = table p.a p.b p.base ∧
        readout K j x.1 = ((contracted X.eval L R hd p.base).submatrix p.a p.b).det := by
  obtain ⟨hN,hD,_,hW,_⟩ := Input.read_bounds r h
  have hn := List.nodup_finRange X.d
  have hall := List.toFinset_finRange X.d
  refine ⟨decision φ X.train hn hall hd hs,?_,?_⟩
  · have hc := sweepRows_cost X.train L R hs (fun t ht => (hW t ht).2) (fun i _ => hD i)
    exact hc.trans (Nat.mul_le_mul_right _ (List.length_finRange.trans_le hN))
  intro x hx hnz
  obtain ⟨he,hm⟩ := trial_sound _ X.train hn (survive _ _ hx)
  obtain ⟨a,b,z,hz,ht⟩ := table_of_mem (S := S) hd x.2
    (fun i => hm i (List.mem_toFinset.mp (by rw [hall]; exact mem_univ _)))
  have ht' : readout K j x.1 = ((contracted X.eval L R hd z).submatrix a b).det := by
    rw [he,ht,table_det X.train hn hall hd]
    rfl
  exact ⟨⟨hd,z,a,b,ht' ▸ hnz⟩,hz,ht,ht'⟩

/-- The rational test with its terminal signed sums. The additional
bounds for all intermediate pivot entries, quotients and products are
given by cell_bound and arithmetic_bound. -/
theorem rational_test {X : Input ℚ} (h : Input.decode ratReader s = some X)
    (φ : ℚ →+* F) {L R : Finset (Fin X.d)} (hd : Disjoint L R) (j : ℕ) :
    let result := sweepRows (menu X.n j L R (grid j)) X.train
    let N := s.length
    (j ≤ partialRank (fun x => φ (X.eval x)) L R ↔
      ∃ x ∈ result.1, readout ℚ j x.1 ≠ 0) ∧
    result.2 ≤ testCost j N (j+1) ∧
    ∀ x ∈ result.1, (rationals.put (readout ℚ j x.1)).length ≤
      2*(j*j + rowBits j N N) + 2*(N*j) + 11 := by
  obtain ⟨ht,hc,_⟩ := on_bits ratReader h φ hd
    (show j < (grid j).card by rw [grid_card]; omega)
  rw [grid_card] at hc
  refine ⟨ht,hc,?_⟩
  intro x hx
  obtain ⟨_,hp,_,ha⟩ := trial_bounds h (Suffix.refl (U := X.train)) L R j
  have he := ha _ (survive _ _ hx)
  have hz : Cleared (denom (coefficients X.train)^j)
      (j*j + rowBits j s.length s.length) (readout ℚ j x.1) := by
    apply Cleared.sum
    · intro σ
      have hs := (Cleared.sign (Equiv.Perm.sign σ)).mul (he (σ,fun _ => 0))
      simpa only [one_mul,zero_add] using hs
    rw [Fintype.card_perm,Fintype.card_fin,pow_mul]
    exact (Nat.factorial_le_pow _).trans (Nat.pow_le_pow_left Nat.lt_two_pow_self.le _)
  apply hz.word hp
  rw [pow_mul]
  exact Nat.pow_le_pow_left (input_tensor h).2.1 _

end TTOrder.Elimination
