module

public import TTOrder.Cost.Prepare.Classifier

/-! Count both the coefficient sweeps and the scalar operations
used in their normalization. Each output coordinate of a matrix is
stored, so subsequent elimination only reads it. -/

@[expose] public section
namespace TTOrder.Prepare
open Finset Product Elimination

variable {I K : Type} [Field K] {n : I → ℕ} {w : List I} {j p D W : ℕ}

def fixedCharge (j : ℕ) : {w : List I} → {p : ℕ} → Train K n w p → ℕ
  | _,_,.nil => 0
  | _,_,.cons (i := i) (s := p) (t := q) _ C =>
    fixedCharge j C + routeOps j p (n i) q

omit [Field K] in
theorem fixed_cost (C : Train K n w p) (hw : ∀ i ≤ w.length, C.bond i ≤ W)
    (hd : ∀ i ∈ w, n i ≤ D) :
    fixedCharge j C ≤ w.length * routeOps j W D W := by
  induction C with
  | nil => exact Nat.zero_le _
  | @cons i w p q G C ih =>
    have hw' (t : ℕ) (ht : t ≤ w.length) : C.bond t ≤ W :=
      hw (t+1) (Nat.succ_le_succ ht)
    have hp : p ≤ W := hw 0 (Nat.zero_le _)
    have hq : q ≤ W := by simpa [Train.bond] using hw' 0 (Nat.zero_le _)
    have hm := hd i List.mem_cons_self
    rw [fixedCharge,List.length_cons,Nat.succ_mul]
    refine Nat.add_le_add (ih hw' (fun _ h => hd _ (List.mem_cons_of_mem _ h))) ?_
    unfold routeOps; gcongr

theorem sum_cost {A : Type} (f : A → ℕ) (l : List A) {c : ℕ}
    (h : ∀ i ∈ l, f i ≤ c) : (l.map f).sum ≤ l.length*c := by
  have ht := List.sum_le_length_nsmul (l.map f) c (by
    intro x hx
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hx
    exact h a ha)
  simpa only [List.length_map,smul_eq_mul] using ht

def normalizeCharge (M : Mat K j) (v : Vector K j 1) :=
  ∑ a : Fin j, ∑ b : Fin j, (Recover.quotient M.transpose ((unpack v) a) b).ops

theorem normalize_cost (M : Mat K j) (v : Vector K j 1) :
    normalizeCharge M v ≤ j*j*Recover.quotientOps j := by
  have h : normalizeCharge M v ≤ ∑ _ : Fin j, ∑ _ : Fin j, Recover.quotientOps j :=
    sum_le_sum fun _ _ => sum_le_sum fun _ _ => Recover.quotient_ops _ _ _
  simpa [mul_assoc] using h

variable [DecidableEq I] [Fintype I] [DecidableEq K]
  {L R : Finset I} (C : Train K n w 1) (P : Pivot C.eval L R j)

def blockCharge (M : Mat K j) (B : Finset I) :=
  let v := collect (channels P B) C
  let x := v.1.map (normalized M)
  v.2 + ((v.1.map (normalizeCharge M)).sum +
    (shrink (List.finRange j ×ˢ List.finRange j) (x.map flattenMap)).2)

def blockOps (j d D W : ℕ) :=
  let r := j*j
  collectOps j d D W + ((r+1) * (r * Recover.quotientOps j) + cost (r+1) r)

theorem block_cost (M : Mat K j) (B : Finset I) (hw : C.Bounded W) (hd : ∀ i ∈ w, n i ≤ D) :
    blockCharge C P M B ≤ blockOps j w.length D W := by
  let v := collect (channels P B) C
  let x := v.1.map (normalized M)
  have hh : v.1.length ≤ j*j+1 := by simpa [v] using collect_size (channels P B) C
  have hs := (shrink_spec (List.finRange j ×ˢ List.finRange j) (x.map flattenMap)
    (by simp) (by simp [List.length_product])).2.2.1
  simp only [List.length_map,Fintype.card_prod,Fintype.card_fin,x] at hs
  exact Nat.add_le_add (collect_cost _ _ (fun i hi => (hw i hi).2) hd)
    (Nat.add_le_add ((sum_cost _ _ (fun a _ => normalize_cost M a)).trans (Nat.mul_le_mul_right _ hh))
      (hs.trans (by unfold cost; gcongr)))

def channelCharge (z : Coord n) (F : Finset (Finset I)) :=
  fixedCharge j C + ((enumerate w F).map (blockCharge C P (minor C P z))).sum

def channelOps (j d D W : ℕ) :=
  d * routeOps j W D W + d * blockOps j d D W

theorem channel_cost (z : Coord n) (F : Finset (Finset I))
    (hw : C.Bounded W) (hd : ∀ i ∈ w, n i ≤ D) :
    channelCharge C P z F ≤ channelOps j w.length D W :=
  Nat.add_le_add (fixed_cost _ (fun i hi => (hw i hi).2) hd)
    ((sum_cost _ _ (fun B _ => block_cost C P _ B hw hd)).trans
      (Nat.mul_le_mul_right _ (enumerate_length _ _)))

end TTOrder.Prepare
