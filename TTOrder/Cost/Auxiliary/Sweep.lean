module

public import TTOrder.Cost.Oracle.Work
public import TTOrder.Upper.Endpoints
public import TTOrder.Upper.High.Query

/-! For a complete cut there are no outside axes. Coordinate probes
alone suffice, even over a field with fewer than six elements.
Charge every row presented to the sweep, before basis selection. -/

@[expose] public section
namespace TTOrder.Oracle.Cut

open Finset
variable {I K : Type} [DecidableEq I] [Fintype I] [Field K]
  {n : I → ℕ} {w : List I} {j p W D : ℕ}

noncomputable def probes (n : I → ℕ) (j : ℕ) (L : Finset I) : Menu K n j :=
  menu n j L Lᶜ ∅

theorem card (n : I → ℕ) (j : ℕ) (L : Finset I) (i : I) :
    (probes (K := K) n j L i).card ≤ n i ^ j := by
  classical
  unfold probes menu
  split
  · exact card_image_le.trans (by simp)
  next hi =>
    rw [ite_eq_left (mem_compl.mpr hi)]
    exact card_image_le.trans (by simp)

theorem cost (C : Train K n w p) (L : Finset I) (j : ℕ)
    (hw : ∀ t ≤ w.length, C.bond t ≤ W) (hd : ∀ i ∈ w, n i ≤ D) :
    trials (probes n j L) C ≤ w.length * (D ^ j * (j.factorial * W^j)) := by
  induction C with
  | nil => simp [trials]
  | @cons i v p q G C ih =>
    have hw' (t : ℕ) (ht : t ≤ v.length) : C.bond t ≤ W :=
      hw (t+1) (Nat.succ_le_succ ht)
    have hq := hw' 0 (Nat.zero_le _)
    rw [Train.bond] at hq
    rw [trials,List.length_cons,add_mul,one_mul,add_comm]
    refine Nat.add_le_add (ih hw' (fun i hi => hd _ (List.mem_cons_of_mem _ hi))) ?_
    exact Nat.mul_le_mul ((card n j L i).trans (Nat.pow_le_pow_left (hd i List.mem_cons_self) _))
      ((sweep_card _ C).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hq j)))

def accepts (C : Train K n w 1) (L : Finset I) (j : ℕ) : Prop :=
  ∃ x ∈ sweep (probes n j L) C, readout K j x.1 ≠ 0

theorem accepts_iff (C : Train K n w 1) (hn : w.Nodup) (ha : w.toFinset = univ)
    (L : Finset I) (j : ℕ) : accepts C L j ↔ j ≤ cutRank C.eval L := by
  classical
  constructor
  · rintro ⟨x,hx,hy⟩
    obtain ⟨r,c,z,_,_,he⟩ := row_witness C hn ha disjoint_compl_right hx
    rw [he] at hy
    rw [← contracted_compl_rank C.eval L z]
    exact (minor_iff _).mpr ⟨r,c,hy⟩
  intro h
  let z : Covectors K n := 0
  rw [← contracted_compl_rank _ _ z] at h
  obtain ⟨r,c,he⟩ := (minor_iff _).mp h
  refine (sweep_nonzero _ C hn).mpr ⟨table r c z,fun i _ =>
    table_mem r c z (fun i => by simp [z]) i,?_⟩
  rwa [table_det C hn ha disjoint_compl_right]

open scoped Classical in
/-- A capped rank and the number of candidate rows spent on it. -/
noncomputable def scan (C : Train K n w 1) (L : Finset I) : ℕ → ℕ × ℕ
  | 0 => (0,0)
  | j+1 =>
    let r := trials (probes n (j+1) L) C
    if accepts C L (j+1) then (j+1,r)
    else let b := scan C L j; (b.1,r+b.2)

theorem scan_eq (C : Train K n w 1) (hn : w.Nodup) (ha : w.toFinset = univ)
    (L : Finset I) (j : ℕ) : (scan C L j).1 = min (cutRank C.eval L) j := by
  induction j with
  | zero => simp [scan]
  | succ j ih =>
    rw [scan]
    dsimp only
    split
    next h => exact (min_eq_right ((accepts_iff C hn ha _ _).mp h)).symm
    next h =>
      rw [accepts_iff C hn ha] at h
      dsimp only
      omega

/-- Bound one probe uniformly for all thresholds 1 through j. -/
def capWork (d D W j : ℕ) := d * (D ^ j * (j.factorial * W^j))

theorem scan_cost (C : Train K n w 1) (L : Finset I) (j : ℕ)
    (hw : ∀ t ≤ w.length, C.bond t ≤ W) (hd : ∀ i ∈ w, n i ≤ D)
    (hW : 0 < W) (hD : 0 < D) :
    (scan C L j).2 ≤ j * capWork w.length D W j := by
  induction j with
  | zero => simp [scan]
  | succ j ih =>
    have step : capWork w.length D W j ≤ capWork w.length D W (j+1) := by
      unfold capWork
      exact Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.pow_le_pow_right hD (Nat.le_succ _))
        (Nat.mul_le_mul (Nat.factorial_le (Nat.le_succ _))
          (Nat.pow_le_pow_right hW (Nat.le_succ _))))
    have last := cost C L (j+1) hw hd
    rw [scan,Nat.succ_mul,add_comm (j * _)]
    dsimp only
    split
    · exact last.trans (Nat.le_add_right _ _)
    exact Nat.add_le_add last (ih.trans (Nat.mul_le_mul_left _ step))

variable {V : Type}

/-- Answer only visited nodes of the adaptive tree. -/
noncomputable def play (C : Train K n w 1) : High.Query I V → V × ℕ
  | .done v => (v,0)
  | .ask S f =>
    let a := scan C S 5
    let b := play C (f a.1)
    (b.1,a.2+b.2)

theorem play_eq (C : Train K n w 1) (hn : w.Nodup) (ha : w.toFinset = univ)
    (q : High.Query I V) : (play C q).1 = q.run (cutRank C.eval) := by
  induction q with
  | done => rfl
  | ask S f ih => simp only [play,High.Query.run,scan_eq C hn ha,ih]

theorem play_cost (C : Train K n w 1) (hn : w.Nodup) (ha : w.toFinset = univ)
    (hw : ∀ t ≤ w.length, C.bond t ≤ W) (hd : ∀ i ∈ w, n i ≤ D)
    (hW : 0 < W) (hD : 0 < D) (q : High.Query I V) :
    (play C q).2 ≤ q.tests (cutRank C.eval) * (5 * capWork w.length D W 5) := by
  induction q with
  | done => simp [play,High.Query.tests]
  | ask S f ih =>
    simp only [play,High.Query.tests,scan_eq C hn ha]
    rw [Nat.succ_mul,add_comm]
    exact Nat.add_le_add (ih _) (scan_cost C S 5 hw hd hW hD)

end TTOrder.Oracle.Cut
