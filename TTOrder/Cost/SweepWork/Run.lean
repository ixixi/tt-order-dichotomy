module

public import TTOrder.Cost.SweepWork.Action

/-! The concrete decision procedure. A successful test also returns
the row and its probe label. The charge covers the field operations
and zero tests up to the decision, excluding inspection of that label. -/

@[expose] public section
namespace TTOrder.SweepWork
open Oracle Encoding Elimination Finset Height

variable {K I : Type} [Field K] [DecidableEq K] [DecidableEq I]
  {n : I → ℕ} {j p q : ℕ} {w : List I}
  (L R : Finset I) (l : List K)

def run (j : ℕ) : {w : List I} → {p : ℕ} →
    Train K n w p → List (Row K n j p) × ℕ
  | _,_,.nil => ([(1,0)],0)
  | _,_,.cons (i := i) (s := p) (t := q) G C =>
    let t := run j C
    let B := candidates L R l G t.1
    let r := pivots B
    (r.1,t.2 + (B.length * ((enum (LiftIndex j p)).length * cellOps j (n i) q) + r.2))

def trials (j : ℕ) : {w : List I} → {p : ℕ} → Train K n w p → List (Row K n j p)
  | _,_,.nil => [(1,0)]
  | _,_,.cons G C => candidates L R l G (run L R l j C).1

theorem retained (j : ℕ) (C : Train K n w p) :
    ∀ x ∈ (run L R l j C).1, x ∈ trials L R l j C := by
  cases C with
  | nil => exact fun _ h => h
  | cons G C =>
    simp only [run,trials]
    exact (pivots_spec (candidates L R l G (run L R l j C).1)).1

theorem sound (C : Train K n w p) (hn : w.Nodup) (x : Row K n j p)
    (hx : x ∈ trials L R l j C) :
    x.1 = bundle C x.2 ∧ ∀ i ∈ w, x.2 i ∈ menu n j L R l.toFinset i := by
  induction C with
  | nil =>
    rw [trials,List.mem_singleton] at hx
    simp [hx,bundle_nil]
  | @cons i v p q G C ih =>
    obtain ⟨hi,hv⟩ := List.nodup_cons.mp hn
    obtain ⟨a,ha,y,hy,rfl⟩ := (candidates_mem L R l G _).mp hx
    obtain ⟨he,hf⟩ := ih hv y (retained L R l j C y hy)
    have h0 : ∀ k ∈ v, Function.update y.2 i a k = y.2 k :=
      fun k hk => Function.update_of_ne (by rintro rfl; contradiction) _ _
    constructor
    · simp only [he,bundle_cons,Function.update_self,bundle_agree C _ _ h0]
    · intro k hk
      rcases List.mem_cons.mp hk with rfl|hk
      · simpa using ha
      · simp only [h0 k hk]
        exact hf _ hk

theorem vanish (C : Train K n w p) (g : LiftState K j p →ₗ[K] K) :
    (∀ x ∈ (run L R l j C).1, g x.1 = 0) ↔
    ZeroOn (sweep (menu n j L R l.toFinset) C) g := by
  induction C with
  | nil => simp [run,sweep,ZeroOn]
  | @cons i v p q G C ih =>
    rw [sweep,old_reduce,expand_zero]
    simp only [run]
    constructor
    · intro h a ha
      apply (ih (g.comp (shift G a))).mp
      intro y hy
      exact (pivots_spec _).2.2.2 g h _ ((candidates_mem L R l G _).mpr ⟨a,ha,y,hy,rfl⟩)
    · intro h x hx
      obtain ⟨a,ha,y,hy,rfl⟩ := (candidates_mem L R l G _).mp ((pivots_spec _).1 _ hx)
      exact (ih _).mpr (h a ha) y hy

theorem run_size (j : ℕ) (C : Train K n w p) :
    (run L R l j C).1.length ≤ maxRank j p := by
  cases C with
  | nil => simpa [run,maxRank] using (show 1 ≤ j.factorial from Nat.factorial_pos j)
  | cons G C =>
    simp only [run,maxRank,← lift_width]
    exact (pivots_spec (candidates L R l G (run L R l j C).1)).2.1

def test (j : ℕ) (C : Train K n w 1) : Option (Row K n j 1) × ℕ :=
  let t := run L R l j C
  (t.1.find? (fun x => decide ((terminal x.1).eval ≠ 0)),
   t.2 + t.1.length * (j.factorial * 2 + 1))

theorem decision [Fintype I] {F : Type} [Field F] (φ : K →+* F)
    (C : Train K n w 1) (hn : w.Nodup) (hall : w.toFinset = univ)
    (hd : Disjoint L R) (hs : j < l.toFinset.card) :
    j ≤ partialRank (fun x => φ (C.eval x)) L R ↔ (test L R l j C).1 ≠ none := by
  rw [compressed_threshold φ C hn hall hd hs]
  apply not_iff_not.mp
  simp only [not_exists,not_and,not_not,test,List.find?_eq_none,decide_eq_true_eq,terminal_eval]
  exact (vanish L R l C (readout K j)).symm

theorem extract [Fintype I] (C : Train K n w 1) (hn : w.Nodup)
    (hall : w.toFinset = univ) (hd : Disjoint L R)
    {x : Row K n j 1} (hx : (test L R l j C).1 = some x) :
    ∃ p : Product.Pivot C.eval L R j, Thin j p.base ∧ x.2 = table p.a p.b p.base ∧
      (terminal x.1).eval = ((contracted C.eval L R hd p.base).submatrix p.a p.b).det := by
  unfold test at hx
  have h := List.mem_of_find?_eq_some hx
  have hnz : readout K j x.1 ≠ 0 := by
    simpa only [decide_eq_true_eq,terminal_eval] using List.find?_some hx
  obtain ⟨he,hm⟩ := sound L R l C hn x (retained L R l j C x h)
  obtain ⟨a,b,z,hz,ht⟩ := table_of_mem (S := l.toFinset) hd x.2
    (fun i => hm i (List.mem_toFinset.mp (by rw [hall]; exact mem_univ _)))
  have ht' : readout K j x.1 = ((contracted C.eval L R hd z).submatrix a b).det := by
    rw [he,ht,table_det C hn hall hd]
  exact ⟨⟨hd,z,a,b,ht' ▸ hnz⟩,hz,ht,(terminal_eval _).trans ht'⟩

end TTOrder.SweepWork
