module

public import TTOrder.Cost.FlatFactor.Height

/-! The suffix invariant distinguishes a terminal column from a genuine
output train. It records precisely which entries still take part in
matrix products, and the positivity of all already finalized bonds. -/

@[expose] public section
namespace TTOrder.FlatFactor

open Encoding
variable {K I : Type} [Field K] [DecidableEq I] {n : I → ℕ} {w : List I}
  {p q r N : ℕ} {P : List K → K → Prop} {ok : Check K}

def Positive (D : Train K n w q) : Prop := ∀ t ≤ w.length, 0 < D.bond t

omit [DecidableEq I] [Field K] in
theorem Positive.cons {i : I} {D : Train K n w q} (hd : Positive D)
    (G : Core K (n i) p q) (hp : 0 < p) : Positive (.cons (i := i) G D) := by
  rintro (_|t) ht
  · exact hp
  exact hd t (Nat.le_of_succ_le_succ ht)

inductive Result (P : List K → K → Prop) (N : ℕ) (l : List K)
    (F : Coord n → Matrix (Fin p) (Fin 1) K) : List I → State K → Prop
  | waiting (v : Matrix (Fin p) (Fin 1) K)
      (he : ∀ x, v = F x) (hs : ∀ i j, P l (v i j)) :
      Result P N l F [] (false,[Flat.block (column v)])
  | ready {i : I} {u : List I} {q : ℕ} (H : Core K (n i) p q) (D : Train K n u q)
      (he : ∀ x, H (x i) * D.run x = F x)
      (hs : ∀ y j k, P l (H y j k)) (hq : q ≤ N) (hd : Positive D) :
      Result P N l F (i :: u) (true,Flat.block H :: Flat.data D)

omit [DecidableEq I] in
theorem Result.train {F : Coord n → Matrix (Fin p) (Fin 1) K}
    {l : List K} {s : State K} (h : Result P N l F w s) (hw : w ≠ []) (hp : 0 < p) :
    ∃ D : Train K n w p, Flat.data D = s.2 ∧ Positive D ∧ ∀ x, D.run x = F x := by
  cases h with
  | waiting => contradiction
  | ready H D he _ _ hd => exact ⟨.cons H D,rfl,hd.cons H hp,he⟩

theorem advance (hc : Closed P) (hn : 1 ≤ N) (hm : ∀ i, n i ≤ N)
    {i : I} (G : Core K (n i) p q) (hp : p ≤ N) (hq : 0 < q ∧ q ≤ N)
    (a : Coord n) (C : Finset I) {l : List K} (hg : Guard ok P (entries G ++ l) N)
    {s : State K} {F : Coord n → Matrix (Fin q) (Fin 1) K}
    (h : Result P N l F w s) :
    Result P N (entries G ++ l) (fun x => G (patch C x a i) * F x)
      (if i ∈ C then i :: w else w)
      (step ok (Flat.block G,(a i).val,decide (i ∈ C)) s) := by
  cases h with
  | waiting v he hs =>
    have hu (x : Fin (n i)) (j : Fin p) (k : Fin 1) :
        P (entries G ++ l) ((G x * v) j k) := by
      rw [Matrix.mul_apply]
      exact hc.extend G l x j (fun z => v z k) (fun z => hs z k)
    by_cases hi : i ∈ C
    · let H : Core K (n i) p 1 := fun x => G x * v
      have ht := hg H (hm i) hp hn hu
      simp only [step,hi,decide_true,Bool.true_or,Bool.and_false,Bool.false_eq_true,
        ite_false,List.getD_cons_zero,List.tail_cons,free,push,ite_true,patch]
      rw [ite_eq_left ht]
      exact .ready H .nil (fun x => by rw [Train.run,Matrix.mul_one,← he]) hu hn
        (by rintro (_|t) _ <;> exact Nat.zero_lt_one)
    · have ht := hg (column (G (a i) * v)) hn hp hn (fun _ => hu _)
      unfold column at ht
      simp only [step,hi,decide_false,Bool.false_or,Bool.false_and,Bool.false_eq_true,
        ite_false,List.getD_cons_zero,List.tail_cons,fixed,push,patch,column]
      rw [ite_eq_left ht]
      exact .waiting _ (fun x => by rw [he]) (hu _)
  | @ready j u r H D he hs hr hd =>
    by_cases hi : i ∈ C
    · have ht := hg G (hm i) hp hq.2 (hc.fresh G l)
      simp only [step,hi,decide_true,Bool.true_or,Bool.and_true,ite_true,push,ht,patch]
      exact .ready G (.cons H D) (fun x => by rw [Train.run,he]) (hc.fresh G l) hq.2
        (hd.cons H hq.1)
    · let A : Core K (n j) p r := fun y => G (a i) * H y
      have hu (x : Fin (n j)) (b : Fin p) (k : Fin r) :
          P (entries G ++ l) (A x b k) := by
        rw [show A x = G (a i) * H x from rfl,Matrix.mul_apply]
        exact hc.extend G l _ b (fun z => H x z k) (fun z => hs _ z k)
      have ht := hg A (hm j) hp hr hu
      simp only [step,hi,decide_false,Bool.false_or,Bool.false_and,Bool.false_eq_true,
        ite_false,List.getD_cons_zero,List.tail_cons,fixed,push,patch]
      rw [ite_eq_left ht]
      exact .ready A D (fun x => by rw [← he,← Matrix.mul_assoc]) hu hr hd

theorem sweep_spec (hc : Closed P) (hn : 1 ≤ N) (hm : ∀ i, n i ≤ N)
    (a : Coord n) (C : Finset I) (U : Train K n w p)
    (hw : ∀ t ≤ w.length, 0 < U.bond t ∧ U.bond t ≤ N)
    (hg : Safe ok P (coefficients U) N) :
    Result P N (coefficients U) (fun x => U.run (patch C x a))
      (w.filter fun i => decide (i ∈ C)) (sweep ok (track a C U)) := by
  induction U with
  | nil =>
    refine Result.waiting 1 (fun _ => rfl) ?_
    intro i j
    rw [Fin.eq_zero i,Fin.eq_zero j,Matrix.one_apply_eq]
    exact hc.unit
  | @cons i w p q G U ih =>
    have hq : 0 < q ∧ q ≤ N := by simpa only [Train.bond] using hw 1 (Nat.succ_le_succ (Nat.zero_le _))
    have h := ih (fun t ht => hw (t+1) (Nat.succ_le_succ ht)) hg.tail
    simp only [List.filter_cons,decide_eq_true_eq]
    exact advance hc hn hm G (hw 0 (Nat.zero_le _)).2 hq a C
      (hg _ ⟨[],List.nil_append _⟩) h

end TTOrder.FlatFactor
