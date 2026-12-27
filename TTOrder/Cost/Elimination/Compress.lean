module

public import TTOrder.Cost.Elimination.Scan
public import TTOrder.Cost.Oracle.Work
public import TTOrder.Cost.Encoding.Train

/-! The concrete list algorithm is valid in any enumeration. For
comparison with the existing set-based oracle we use Finset.toList
to fix an enumeration, without a complexity claim for enumeration. -/

@[expose] public section
namespace TTOrder.Elimination

open Oracle Finset

variable {K X L : Type} [Field K] [Fintype X]

def ZeroOn (A : Finset (Record K X L)) (g : (X → K) →ₗ[K] K) :=
  ∀ x ∈ A, g x.1 = 0

variable [DecidableEq K]

noncomputable def compress (B : Finset (Record K X L)) :
    Finset (Record K X L) × ℕ := by
  classical
  let r := select (univ.toList : List X) B.toList
  exact (r.1.toFinset,r.2)

theorem compress_spec (B : Finset (Record K X L)) :
    let R := compress B
    R.1 ⊆ B ∧ R.1.card ≤ Fintype.card X ∧
      R.2 ≤ cost B.card (Fintype.card X) ∧ ∀ g, ZeroOn R.1 g ↔ ZeroOn B g := by
  classical
  obtain ⟨hs,hl,hc,hz⟩ := selection (univ.toList : List X) B.toList
    (by simp) (by simp)
  rw [length_toList] at hc
  have h : (compress B).1 ⊆ B := by
    intro x hx
    exact mem_toList.mp (hs x (List.mem_toFinset.mp hx))
  refine ⟨h,(List.toFinset_card_le _).trans hl,hc,fun g => ⟨?_,?_⟩⟩
  · intro he x hx
    exact hz g (fun a ha => he a (List.mem_toFinset.mpr ha)) x (mem_toList.mpr hx)
  · exact fun he x hx => he _ (h hx)

omit [DecidableEq K] in
theorem old_reduce (B : Finset (Record K X L)) (g) : ZeroOn (reduce B) g ↔ ZeroOn B g :=
  ⟨reduce_vanish B g,fun h x hx => h x (reduce_subset _ hx)⟩

variable {I : Type} [DecidableEq I] {n : I → ℕ} {w : List I} {p q j D W : ℕ}

omit [DecidableEq K] in
theorem expand_zero (A : Menu K n j) {i : I} (G : Encoding.Core K (n i) p q)
    (B : Finset (Row K n j q)) (g : LiftState K j p →ₗ[K] K) :
    ZeroOn (expand A G B) g ↔ ∀ u ∈ A i, ZeroOn B (g.comp (shift G u)) := by
  constructor
  · intro hz u hu v hv
    exact hz _ ((mem_expand A G B).mpr ⟨u,hu,v,hv,rfl⟩)
  intro hz a ha
  obtain ⟨u,hu,v,hv,rfl⟩ := (mem_expand A G B).mp ha
  exact hz u hu v hv

/-- From the rightmost layer, perform the same candidate expansion as
the rank oracle and the explicit pivot scan at each layer. Count
only the elementary field operations and tests of the pivot scans. -/
noncomputable def sweepRows (A : Menu K n j) :
    {w : List I} → {p : ℕ} → Train K n w p → Finset (Row K n j p) × ℕ
  | _,_,.nil => ({(1,0)},0)
  | _,_,.cons G C =>
    let y := sweepRows A C
    let r := compress (expand A G y.1)
    (r.1,y.2 + r.2)

theorem sweepRows_equiv (A : Menu K n j) (C : Train K n w p)
    (g : LiftState K j p →ₗ[K] K) :
    ZeroOn (sweepRows A C).1 g ↔ ZeroOn (sweep A C) g := by
  induction C with
  | nil => rfl
  | cons G C ih =>
    simp only [sweepRows,sweep]
    rw [(compress_spec _).2.2.2,old_reduce,expand_zero,expand_zero]
    simp only [ih]

theorem decision [Fintype I] {F : Type} [Field F] (φ : K →+* F)
    (C : Train K n w 1) (hn : w.Nodup) (hall : w.toFinset = univ)
    {L R : Finset I} (hd : Disjoint L R) {S : Finset K} (hs : j < S.card) :
    j ≤ partialRank (fun x => φ (C.eval x)) L R ↔
      ∃ x ∈ (sweepRows (menu n j L R S) C).1, readout K j x.1 ≠ 0 := by
  rw [compressed_threshold φ C hn hall hd hs]
  apply not_iff_not.mp
  simp only [not_exists,not_and,not_not]
  exact (sweepRows_equiv _ C (readout K j)).symm

theorem sweepRows_card (A : Menu K n j) (C : Train K n w p) :
    (sweepRows A C).1.card ≤ j.factorial * p ^ j := by
  cases C with
  | nil => simpa [sweepRows] using (show 1 ≤ j.factorial from Nat.factorial_pos j)
  | cons G C =>
    rw [sweepRows,← lift_width]
    exact (compress_spec _).2.1

theorem cost_mono {m m' k k' : ℕ} (hm : m ≤ m') (hk : k ≤ k') :
    cost m k ≤ cost m' k' :=
  Nat.mul_le_mul hk (Nat.mul_le_mul hm
    (Nat.add_le_add_left (Nat.mul_le_mul_left _ hk) _))

omit [DecidableEq K] in
theorem expand_card (A : Menu K n j) {i : I} (G : Encoding.Core K (n i) p q)
    (B : Finset (Row K n j q)) :
    (expand A G B).card ≤ (A i).card * B.card := by
  classical
  apply card_image_le.trans
  exact card_product _ _ |>.le

theorem sweepRows_cost (C : Train K n w p) (L R : Finset I)
    {S : Finset K} (hs : j < S.card)
    (hw : ∀ t ≤ w.length, C.bond t ≤ W) (hd : ∀ i ∈ w, n i ≤ D) :
    let k := j.factorial * W^j
    (sweepRows (menu n j L R S) C).2 ≤ w.length * cost ((D*S.card+1)^j * k) k := by
  classical
  let A := menu n j L R S
  induction C with
  | nil => simp [sweepRows]
  | @cons i v p q G C ih =>
    have hw' (t) (ht : t ≤ v.length) : C.bond t ≤ W := hw (t+1) (Nat.succ_le_succ ht)
    have hp : p ≤ W := by simpa only [Train.bond] using hw 0 (Nat.zero_le _)
    have hq : q ≤ W := by simpa only [Train.bond] using hw' 0 (Nat.zero_le _)
    have hm : (expand A G (sweepRows A C).1).card ≤
        (D*S.card+1)^j * (j.factorial * W^j) := by
      apply (expand_card A G _).trans
      exact Nat.mul_le_mul
        ((menu_card n L R hs i).trans (Nat.pow_le_pow_left
          (Nat.add_le_add_right (Nat.mul_le_mul_right _ (hd i List.mem_cons_self)) _) _))
        ((sweepRows_card _ _).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hq _)))
    have hk : Fintype.card (LiftIndex j p) ≤ j.factorial * W^j := by
      rw [lift_width]
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hp _)
    simp only [sweepRows,List.length_cons,Nat.succ_mul v.length]
    exact Nat.add_le_add (ih hw' (fun i hi => hd _ (List.mem_cons_of_mem _ hi)))
      ((compress_spec _).2.2.1.trans (cost_mono hm hk))

end TTOrder.Elimination
