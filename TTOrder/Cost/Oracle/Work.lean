module

public import TTOrder.Cost.Oracle.Threshold
public import TTOrder.Algebra.Product.Pivot

/-! Count candidate rows before reduction, including repeated rows.
A successful label is already a coordinate pivot for the rank cube. -/

@[expose] public section
namespace TTOrder.Oracle

variable {K I : Type} [Field K] [DecidableEq I] {n : I → ℕ} {j p W D : ℕ}
  {L R : Finset I} {S : Finset K} {w : List I}

noncomputable def trials (A : Menu K n j) :
    {w : List I} → {p : ℕ} → Train K n w p → ℕ
  | _,_,.nil => 0
  | _,_,.cons (i := i) _ C => (A i).card * (sweep A C).card + trials A C

theorem trials_bound (C : Train K n w p) (L R : Finset I) (hs : j < S.card)
    (hw : ∀ t ≤ w.length, C.bond t ≤ W) (hd : ∀ i ∈ w, n i ≤ D) :
    trials (menu n j L R S) C ≤ w.length * ((D * S.card + 1)^j * (j.factorial * W^j)) := by
  induction C with
  | nil => simp [trials]
  | @cons i v p q G C ih =>
    have hw' (t : ℕ) (ht : t ≤ v.length) : C.bond t ≤ W :=
      hw (t+1) (by simpa using ht)
    have hq := hw' 0 (Nat.zero_le _)
    rw [Train.bond] at hq
    rw [trials,List.length_cons,add_mul,one_mul,add_comm]
    refine Nat.add_le_add (ih hw' (fun i hi => hd _ (List.mem_cons_of_mem _ hi))) ?_
    exact Nat.mul_le_mul ((menu_card n L R hs i).trans
        (Nat.pow_le_pow_left (Nat.add_le_add (Nat.mul_le_mul_right _ (hd i List.mem_cons_self)) (Nat.le_refl 1)) j))
      ((sweep_card _ C).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hq j)))

variable [Fintype I]

theorem row_pivot (C : Train K n w 1) (hn : w.Nodup) (hall : w.toFinset = Finset.univ)
    (hd : Disjoint L R) {x : Row K n j 1} (hx : x ∈ sweep (menu n j L R S) C)
    (hne : readout K j x.1 ≠ 0) :
    ∃ p : Product.Pivot C.eval L R j, Thin j p.base ∧ x.2 = table p.a p.b p.base ∧
      readout K j x.1 = ((contracted C.eval L R hd p.base).submatrix p.a p.b).det := by
  obtain ⟨r,c,z,hz,h,e⟩ := row_witness C hn hall hd hx
  exact ⟨⟨hd,z,r,c,e ▸ hne⟩,hz,h,e⟩

theorem compressed_threshold {F : Type} [Field F] (φ : K →+* F)
    (C : Train K n w 1) (hn : w.Nodup) (hall : w.toFinset = Finset.univ)
    (hd : Disjoint L R) (hs : j < S.card) :
    j ≤ partialRank (fun a => φ (C.eval a)) L R ↔
      ∃ x ∈ sweep (menu n j L R S) C, readout K j x.1 ≠ 0 :=
  (generic_threshold φ _ hd hs).trans (sweep_threshold C hn hall hd hs)

end TTOrder.Oracle
