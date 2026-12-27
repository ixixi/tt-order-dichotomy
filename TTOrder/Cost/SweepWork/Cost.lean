module

public import TTOrder.Cost.SweepWork.Run

/-! The expansion charge is obtained by summing the operation count of
the actual terms over all generated cells. The decision charge adds
pivot passes and a full pass over the terminal rows. -/

@[expose] public section
namespace TTOrder.SweepWork
open Oracle Encoding Elimination Finset Height

variable {K I : Type} [Field K] [DecidableEq K] [DecidableEq I]
  {n : I → ℕ} {j p q D W : ℕ} {w : List I}
  (L R : Finset I) (l : List K)

private theorem total {X : Type} (l : List X) {f : X → ℕ} {c : ℕ}
    (h : ∀ x ∈ l, f x ≤ c) : (l.map f).sum ≤ l.length*c := by
  have t := List.sum_le_length_nsmul (l.map f) c (by
    intro x hx
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hx
    exact h a ha)
  simpa only [List.length_map,smul_eq_mul] using t

theorem expansion_ops {i : I} (G : Core K (n i) p q) (B : List (Row K n j q)) :
    ((jobs L R l i B).map fun a => ((enum (LiftIndex j p)).map fun x =>
      (entry G a.1 a.2.1 x).ops).sum).sum ≤
    (candidates L R l G B).length * ((enum (LiftIndex j p)).length * cellOps j (n i) q) := by
  rw [candidates,List.length_map]
  apply total
  intro a ha
  obtain ⟨u,hu,ha⟩ := List.mem_flatMap.mp ha
  obtain ⟨v,_,rfl⟩ := List.mem_map.mp ha
  exact total _ fun x _ => entry_ops G u v.1 x (probe_ops hu)

omit [DecidableEq K] [DecidableEq I] in
theorem final_ops (B : List (Row K n j 1)) :
    (B.map fun a => (terminal a.1).ops + 1).sum ≤ B.length * (j.factorial*2+1) :=
  total _ fun _ _ => Nat.succ_le_succ (terminal_ops _)

def layerOps (j D W g : ℕ) :=
  let k := maxRank j W
  let m := (D*g+1)^j * k
  m * (k * cellOps j D W) + cost m k

def totalOps (j d D W g : ℕ) := d * layerOps j D W g + j.factorial * (j.factorial*2+1)

theorem run_cost_of {g : ℕ} (C : Train K n w p)
    (ha : ∀ i ∈ w, (probes n j L R l i).length ≤ (D*g+1)^j)
    (hw : ∀ t ≤ w.length, C.bond t ≤ W) (hd : ∀ i ∈ w, n i ≤ D) :
    (run L R l j C).2 ≤ w.length * layerOps j D W g := by
  induction C with
  | nil => simp [run]
  | @cons i v p q G C ih =>
    have hw' (t) (ht : t ≤ v.length) : C.bond t ≤ W := hw (t+1) (Nat.succ_le_succ ht)
    have hp : p ≤ W := by simpa only [Train.bond] using hw 0 (Nat.zero_le _)
    have hq : q ≤ W := by simpa only [Train.bond] using hw' 0 (Nat.zero_le _)
    have hi := hd i List.mem_cons_self
    let B := candidates L R l G (run L R l j C).1
    have hm : B.length ≤ (D*g+1)^j * maxRank j W := by
      unfold B
      rw [candidates,List.length_map,jobs_size]
      exact Nat.mul_le_mul
        (ha i List.mem_cons_self)
        ((run_size L R l j C).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hq _)))
    have hk : Fintype.card (LiftIndex j p) ≤ maxRank j W := by
      rw [lift_width]
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hp _)
    simp only [run,List.length_cons,Nat.succ_mul v.length,enum_size]
    exact Nat.add_le_add (ih (fun i hi => ha _ (List.mem_cons_of_mem _ hi)) hw' (fun i hi => hd _ (List.mem_cons_of_mem _ hi)))
      (Nat.add_le_add (Nat.mul_le_mul hm (Nat.mul_le_mul hk (cellOps_mono hi hq)))
        ((pivots_spec B).2.2.1.trans (cost_mono hm hk)))

theorem run_cost (C : Train K n w p) (hs : j < l.toFinset.card)
    (hw : ∀ t ≤ w.length, C.bond t ≤ W) (hd : ∀ i ∈ w, n i ≤ D) :
    (run L R l j C).2 ≤ w.length * layerOps j D W l.length := by
  apply run_cost_of L R l C _ hw hd
  exact fun i hi => (probes_size n L R l hs i).trans (Nat.pow_le_pow_left
    (Nat.add_le_add_right (Nat.mul_le_mul_right _ (hd i hi)) _) _)

theorem test_cost (C : Train K n w 1) (hs : j < l.toFinset.card)
    (hw : ∀ t ≤ w.length, C.bond t ≤ W) (hd : ∀ i ∈ w, n i ≤ D) :
    (test L R l j C).2 ≤ totalOps j w.length D W l.length := by
  have h := run_size L R l j C
  rw [maxRank,one_pow,mul_one] at h
  exact Nat.add_le_add (run_cost L R l C hs hw hd) (Nat.mul_le_mul_right _ h)

variable {c : Code K} {X : Input K} {s : Bits}

theorem on_bits (r : Reader c) (h : Input.decode r s = some X)
    {F : Type} [Field F] (φ : K →+* F) {L R : Finset (Fin X.d)} (hd : Disjoint L R)
    (hs : j < l.toFinset.card) :
    let result := test L R l j X.train
    let N := s.length
    (j ≤ partialRank (fun x => φ (X.eval x)) L R ↔ result.1 ≠ none) ∧
      result.2 ≤ totalOps j N N N l.length ∧
      ∀ x, result.1 = some x → ∃ p : Product.Pivot X.eval L R j,
        Thin j p.base ∧ x.2 = table p.a p.b p.base ∧
        (terminal x.1).eval = ((contracted X.eval L R hd p.base).submatrix p.a p.b).det := by
  obtain ⟨hN,hD,_,hW,_⟩ := Input.read_bounds r h
  have hn := List.nodup_finRange X.d
  have hall := List.toFinset_finRange X.d
  exact ⟨decision L R l φ X.train hn hall hd hs,
    (test_cost L R l X.train hs (fun t ht => (hW t ht).2) (fun i _ => hD i)).trans
      (Nat.add_le_add_right (Nat.mul_le_mul_right _ (List.length_finRange.trans_le hN)) _),
    fun x hx => extract L R l X.train hn hall hd hx⟩

end TTOrder.SweepWork
