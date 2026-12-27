module

public import TTOrder.Cost.SweepWork.Safe

/-! All pivot histories of all candidate lists. The work matrices
described by During are precisely the ones used by pass, since
refresh_eq identifies each dense update with its algebraic form. -/

@[expose] public section
namespace TTOrder.SweepWork
open Oracle Encoding Height Elimination

variable {I Y Z : Type} {j N p q : ℕ}

def PivotSafe (P : ℚ → Prop) (cols : List Y) (B : List (Record ℚ Y Z)) : Prop :=
  ∀ W, During cols (B.map start) W →
    (∀ v ∈ W, ∀ k, P (v.1 k)) ∧
    ∀ i u, choose i W = some u → ∀ v ∈ W, ∀ k, (residual i u v k).Safe P

theorem pivot_safe [DecidableEq Y] [Fintype Y]
    {D : ℕ} {B : List (Record ℚ Y Z)} (hk : Fintype.card Y ≤ maxRank j N)
    (hd : 0 < D) (hs : D ≤ 2^rowBits j N N)
    (ha : ∀ x ∈ B, good D (rowBits j N N) x.1) (cols : List Y) :
    PivotSafe (Fits j N) cols B := by
  intro W t
  have h (v) (hv : v ∈ W) (i) : Fits j N (v.1 i) :=
    Fits.cell ((during_word ha hd hs t hv i).trans (workBits_mono hk))
  refine ⟨h,?_⟩
  intro i u he v hv k
  have hu := (choose_some he).1
  obtain ⟨hq,hp,hr⟩ := update_sizes ha hd hs t he hv k
  have hm : workBits (Fintype.card Y) (rowBits j N N) ≤ entryBits j N := workBits_mono hk
  have hq' : Fits j N (v.1 i / u.1 i) := by
    unfold Fits wordLimit mulBits divBits
    unfold divBits at hq
    omega
  have hp' : Fits j N (v.1 i / u.1 i * u.1 k) := by
    unfold Fits wordLimit mulBits divBits
    unfold mulBits divBits at hp
    omega
  exact ⟨Fits.cell (hr.trans hm),h v hv k, hp',⟨hq',h v hv i,h u hu i⟩,h u hu k⟩

variable [DecidableEq I] {n : I → ℕ} {w v : List I}

omit [DecidableEq I] in
theorem drop_layer {i : I} {r : ℕ} {V : Train ℚ n v r} {G : Core ℚ (n i) p q}
    {C : Train ℚ n w q} (h : Suffix (.cons (i := i) G C) V) : Suffix C V := by
  induction h with
  | refl => exact .cons G .refl
  | cons F _ ih => exact .cons F ih

variable (L R : Finset I)

def TraceSafe (l : List ℚ) (j N : ℕ) (C : Train ℚ n w 1) : Prop :=
  (∀ {a : List I} {r : ℕ} {U : Train ℚ n a r}, Suffix U C →
    PivotSafe (Fits j N) (enum (LiftIndex j r)) (trials L R l j U)) ∧
  (∀ {a : List I} {p q : ℕ} {i : I} {U : Train ℚ n a q} {G : Core ℚ (n i) p q},
    Suffix (.cons (i := i) G U) C →
    ∀ z ∈ jobs L R l i (run L R l j U).1,
      ∀ x, (entry G z.1 z.2.1 x).Safe (Fits j N)) ∧
  (∀ x ∈ (run L R l j C).1, FinalSafe j N x.1)

abbrev AllSafe (j N : ℕ) (C : Train ℚ n w 1) :=
  TraceSafe L R (points j) j N C

theorem rows_good (j : ℕ) {C : Train ℚ n w 1}
    (hn : w.Nodup) (hd : w.length ≤ N) (hw : ∀ t ≤ w.length, C.bond t ≤ N)
    (hb : payload (coefficients C) ≤ N) {U : Train ℚ n v p} (hu : Suffix U C) :
    let D := denom (coefficients U)^j
    let m := rowBits j N N
    Fintype.card (LiftIndex j p) ≤ maxRank j N ∧
    0 < D ∧ D ≤ 2^m ∧
    ∀ x ∈ trials L R (points j) j U, good D m x.1 := by
  obtain ⟨hv,hl,hp,ht⟩ := hu.bounds hn hw
  have hm := ht.trans hb
  refine ⟨?_,Nat.pow_pos (denom_pos _),?_,?_⟩
  · rw [lift_width]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hp _)
  · refine (Nat.pow_le_pow_left (denom_bound _) j).trans ?_
    rw [← pow_mul]
    exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ (by omega))
  intro x hx k
  obtain ⟨he,ha⟩ := sound L R (points j) U hv x hx
  rw [points_grid] at ha
  rw [he]
  exact (bundle_entry U x.2 ha k).mono (rowBits_mono hm (hl.trans hd))

theorem all_safe (j : ℕ) (C : Train ℚ n w 1)
    (hn : w.Nodup) (hd : w.length ≤ N) (hw : ∀ t ≤ w.length, C.bond t ≤ N)
    (hb : payload (coefficients C) ≤ N) (hi : ∀ i, n i ≤ N) :
    AllSafe L R j N C := by
  refine ⟨?_,?_,?_⟩
  · intro a r U hu
    obtain ⟨hk,hd',hs,ha⟩ := rows_good L R j hn hd hw hb hu
    exact pivot_safe hk hd' hs ha _
  · intro a p q i U G hu z hz x
    have ht := drop_layer hu
    have hq := (ht.bounds hn hw).2.2.1
    have hG := (hu.bounds hn hw).2.2.2.trans hb
    rw [coefficients,payload_append] at hG
    obtain ⟨_,hd',hs,ha⟩ := rows_good L R j hn hd hw hb ht
    obtain ⟨u,hu',hz⟩ := List.mem_flatMap.mp hz
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hz
    exact entry_safe ((Nat.le_add_right _ _).trans hG) (hi i) hq hu' hd' hs
      (ha _ (retained L R (points j) j U y hy)) x
  · intro x hx
    obtain ⟨he,ha⟩ := sound L R (points j) C hn x (retained L R (points j) j C x hx)
    rw [points_grid] at ha
    have hc : good (denom (coefficients C)^j) (rowBits j N N) x.1 := by
      rw [he]
      exact fun k => (bundle_entry C x.2 ha k).mono (rowBits_mono hb hd)
    have hs : denom (coefficients C)^j ≤ 2^rowBits j N N := by
      refine (Nat.pow_le_pow_left (denom_bound _) j).trans ?_
      rw [← pow_mul]
      exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ (by omega))
    exact terminal_safe (Nat.pow_pos (denom_pos _)) hs hc

end TTOrder.SweepWork
