module

public import TTOrder.Cost.Elimination.Cells
public import TTOrder.Cost.Elimination.Compress

/-! The list scan may keep different rows from the abstract oracle.
Trace the labels recursively to bound the entries of its own work
matrices, including the rows discarded at earlier layers. -/

@[expose] public section
namespace TTOrder.Elimination

open Oracle Encoding Height

variable {K I : Type} [Field K] [DecidableEq K] [DecidableEq I]
  {n : I → ℕ} {w : List I} {j p : ℕ}

noncomputable def trialRows (A : Menu K n j) :
    {w : List I} → {p : ℕ} → Train K n w p → Finset (Row K n j p)
  | _,_,.nil => {(1,0)}
  | _,_,.cons G C => expand A G (sweepRows A C).1

theorem survive (A : Menu K n j) (C : Train K n w p) :
    (sweepRows A C).1 ⊆ trialRows A C := by
  cases C with
  | nil => exact fun _ h => h
  | cons G C => exact (compress_spec _).1

theorem trial_sound (A : Menu K n j) (C : Train K n w p) (hn : w.Nodup)
    {x : Row K n j p} (hx : x ∈ trialRows A C) :
    x.1 = bundle C x.2 ∧ ∀ i ∈ w, x.2 i ∈ A i := by
  induction C with
  | nil =>
    rw [trialRows,Finset.mem_singleton] at hx
    simp [hx,bundle_nil]
  | @cons i v p q G C ih =>
    obtain ⟨hi,hv⟩ := List.nodup_cons.mp hn
    obtain ⟨a,ha,y,hy,hxy⟩ := (mem_expand A G _).mp hx
    obtain ⟨he,hf⟩ := ih hv (survive A C hy)
    rw [← hxy]
    have h0 : ∀ k ∈ v, Function.update y.2 i a k = y.2 k :=
      fun k hk => Function.update_of_ne (by rintro rfl; contradiction) _ _
    constructor
    · simp only [he,bundle_cons,Function.update_self,bundle_agree C _ _ h0]
    · intro k hk
      rcases List.mem_cons.mp hk with rfl|hk
      · simpa using ha
      · simp only [h0 k hk]
        exact hf _ hk

variable {X : Input ℚ} {s : Bits} {L R : Finset (Fin X.d)}

theorem trial_bounds (h : Input.decode ratReader s = some X)
    {v : List (Fin X.d)} {U : Train ℚ X.n v p} (hu : Suffix U X.train)
    (L R : Finset (Fin X.d)) (j : ℕ) :
    let D := denom (coefficients U)^j
    let m := rowBits j s.length s.length
    Fintype.card (LiftIndex j p) ≤ maxRank j s.length ∧
    0 < D ∧ D ≤ 2^m ∧
    ∀ x ∈ trialRows (menu X.n j L R (grid j)) U, good D m x.1 := by
  obtain ⟨hd,_,_,hw,_⟩ := Input.read_bounds ratReader h
  obtain ⟨hn,hv,hp,hb⟩ := hu.bounds (List.nodup_finRange _) (fun k hk => (hw k hk).2)
  rw [List.length_finRange] at hv
  have hm := hb.trans (Height.input_bounds h)
  refine ⟨?_,Nat.pow_pos (denom_pos _),?_,?_⟩
  · rw [lift_width]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hp _)
  · refine (Nat.pow_le_pow_left (denom_bound _) j).trans ?_
    rw [← pow_mul]
    exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ (by omega))
  intro x hx k
  obtain ⟨he,ht⟩ := trial_sound _ U hn hx
  rw [he]
  exact (bundle_entry U x.2 ht k).mono (rowBits_mono hm (hv.trans hd))

theorem workBits_mono {k r m : ℕ} (hk : k ≤ r) : workBits k m ≤ workBits r m := by
  have h := Nat.succ_le_succ hk
  exact Nat.add_le_add_right (Nat.mul_le_mul_left _
    (Nat.add_le_add (Nat.mul_le_mul h h) (Nat.mul_le_mul_left _ h))) _

def entryBits (j N : ℕ) := workBits (maxRank j N) (rowBits j N N)

/-- Every elimination pass at every suffix, on arbitrary enumerations
of the actual candidate rows. -/
theorem cell_bound (h : Input.decode ratReader s = some X)
    {v : List (Fin X.d)} {U : Train ℚ X.n v p} (hu : Suffix U X.train)
    (L R : Finset (Fin X.d)) (B : List (Row ℚ X.n j p))
    (hB : ∀ x ∈ B, x ∈ trialRows (menu X.n j L R (grid j)) U)
    {cols : List (LiftIndex j p)} {W} (t : During cols (B.map start) W)
    {y : Work ℚ (LiftIndex j p) (Plan ℚ X.n j)} (hy : y ∈ W) (k : LiftIndex j p) :
    (rationals.put (y.1 k)).length ≤ entryBits j s.length := by
  obtain ⟨hk,hd,hs,ha⟩ := trial_bounds h hu L R j
  exact (during_word (fun x hx => ha x (hB x hx)) hd hs t hy k).trans (workBits_mono hk)

theorem arithmetic_bound (h : Input.decode ratReader s = some X)
    {v : List (Fin X.d)} {U : Train ℚ X.n v p} (hu : Suffix U X.train)
    (L R : Finset (Fin X.d)) (B : List (Row ℚ X.n j p))
    (hB : ∀ x ∈ B, x ∈ trialRows (menu X.n j L R (grid j)) U)
    {cols : List (LiftIndex j p)} {W} (t : During cols (B.map start) W)
    {i : LiftIndex j p} {u y : Work ℚ (LiftIndex j p) (Plan ℚ X.n j)}
    (he : choose i W = some u) (hy : y ∈ W) (k : LiftIndex j p) :
    let H := entryBits j s.length
    let a := y.1 i / u.1 i
    (rationals.put a).length ≤ divBits H ∧
      (rationals.put (a * u.1 k)).length ≤ mulBits H ∧
      (rationals.put (y.1 k - a * u.1 k)).length ≤ H := by
  obtain ⟨hk,hd,hs,ha⟩ := trial_bounds h hu L R j
  obtain ⟨ha,hb,hc⟩ := update_sizes (fun x hx => ha x (hB x hx)) hd hs t he hy k
  have hm := workBits_mono (m := rowBits j s.length s.length) hk
  have hd' : divBits _ ≤ divBits (entryBits j s.length) :=
    Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.add_le_add hm hm)) _
  exact ⟨ha.trans hd',hb.trans (Nat.add_le_add_right
    (Nat.mul_le_mul_left _ (Nat.add_le_add hd' hm)) _),hc.trans hm⟩

end TTOrder.Elimination
