module

public import TTOrder.Cost.SweepWork.Trace
public import TTOrder.Cost.SweepWork.Auxiliary

/-! A list implementation of the rank oracle, with explicit scalar
costs and bounds on the encodings of its rational operands. The same
bounds apply on complete cuts, where a grid need not be supplied.
The charge does not count manipulating indices, labels, or bit strings. -/

@[expose] public section
namespace TTOrder.SweepWork
open Oracle Encoding Height Finset

variable {I : Type} [Fintype I] [DecidableEq I] {n : I → ℕ} {w : List I}
  {N p : ℕ} (L : Finset I)

theorem cut_probes (n : I → ℕ) (j : ℕ) (i : I) :
    probes n j L Lᶜ ([] : List ℚ) i = probes n j L Lᶜ (points j) i := by
  unfold probes
  split
  · rfl
  next h => simp only [ite_eq_left (mem_compl.mpr h)]

theorem cut_run (j : ℕ) (C : Train ℚ n w p) :
    run L Lᶜ [] j C = run L Lᶜ (points j) j C := by
  induction C with
  | nil => rfl
  | cons G C ih => simp only [run,ih,candidates,jobs,cut_probes]

theorem cut_trials (j : ℕ) (C : Train ℚ n w p) :
    trials L Lᶜ [] j C = trials L Lᶜ (points j) j C := by
  cases C with
  | nil => rfl
  | cons G C => simp only [trials,cut_run,candidates,jobs,cut_probes]

/-- All complete-cut sweeps used by the adaptive query evaluator,
with no assumptions on the tree or its answers. -/
theorem cut_safe (j : ℕ) (C : Train ℚ n w 1)
    (hn : w.Nodup) (hd : w.length ≤ N) (hw : ∀ t ≤ w.length, C.bond t ≤ N)
    (hb : payload (coefficients C) ≤ N) (hi : ∀ i, n i ≤ N) :
    TraceSafe L Lᶜ [] j N C := by
  simpa only [AllSafe,TraceSafe,cut_trials,cut_run,jobs,cut_probes] using
    all_safe L Lᶜ j C hn hd hw hb hi

variable {F : Type} [Field F] {s : Bits} {X : Input ℚ}

/-- On a decoded rational input the scalar operations and zero tests
have a polynomial bound for each fixed j. All operands and results of
all reductions and pivot updates have encodings of polynomial length.
An accepting result gives the label of an actual nonzero minor. -/
theorem rational (h : Input.decode ratReader s = some X) (φ : ℚ →+* F)
    {L R : Finset (Fin X.d)} (hd : Disjoint L R) (j : ℕ) :
    let result := test L R (points j) j X.train
    let N := s.length
    (j ≤ partialRank (fun x => φ (X.eval x)) L R ↔ result.1 ≠ none) ∧
    result.2 ≤ totalOps j N N N (j+1) ∧ AllSafe L R j N X.train ∧
    ∀ x, result.1 = some x → ∃ p : Product.Pivot X.eval L R j,
      Thin j p.base ∧ x.2 = table p.a p.b p.base ∧
      (terminal x.1).eval = ((contracted X.eval L R hd p.base).submatrix p.a p.b).det := by
  obtain ⟨ha,hc,hp⟩ := on_bits (points j) ratReader h φ hd
    (show j < (points j).toFinset.card by rw [points_grid,grid_card]; omega)
  rw [points,List.length_map,List.length_range] at hc
  obtain ⟨hN,hD,_,hW,_⟩ := Input.read_bounds ratReader h
  exact ⟨ha,hc,all_safe L R j X.train (List.nodup_finRange _)
    (List.length_finRange.trans_le hN) (fun t ht => (hW t ht).2) (Height.input_bounds h) hD,hp⟩

end TTOrder.SweepWork
