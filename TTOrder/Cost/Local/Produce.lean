module

public import TTOrder.Cost.Local.Write

/-! Completeness of the list format, with explicit bounds on the keys,
values and number of entries at each position. -/

@[expose] public section
namespace TTOrder.Local

open Height Oracle Encoding
variable {K I : Type} [Field K] [DecidableEq K] [DecidableEq I] {n : I → ℕ}
  {w : List I} {p q j N m : ℕ} {P : K → Prop}

omit [DecidableEq K] in
theorem chain_bound {S : Finset I} {C : Train K n w p} {A : Frame K j p}
    (h : Chain P S C A) : Bounded P A := by
  cases C <;> rw [Chain] at h <;> exact h.1

theorem write_link (A : Frame K j p) (B : Raw K j) (G : Core K m p q) (l : Bool)
    (hp : p ≤ N) (hq : q ≤ N) (hm : m ≤ N)
    (ha : Bounded P A) (hb : Bounded P (readFrame q B)) (h : Link P A (readFrame q B) G l) :
    ∃ R : Raw K j, readFrame p R = A ∧ Limits P N R ∧ transition R B (Flat.block G) l = true := by
  unfold Link at h
  choose c hc he using h
  let f := fun v : (Fin j → Fin m) × Fin B.1 × Fin A.r => c v.1 v.2.1 v.2.2
  let L := table mixKey f
  obtain ⟨hl,hs⟩ := mix_limits hm
    (hb.1.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hq j)))
    (ha.1.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hp j))) c hc
  refine ⟨store A L,read_store A L,store_limits A ha hp L hl hs,
    (transition_iff _ _ _ _).mpr ⟨ha.1,fun z a => ?_⟩⟩
  refine Eq.trans ?_ (he z a)
  apply Finset.sum_congr rfl
  intro i _
  have hv : coeff (store A L) (key z) a.val i.val = c z a i :=
    fetch_table mix_inj f (z,a,i)
  rw [hv]
  have hw : (readFrame p (store A L)).row i = A.row i := by
    funext x
    exact fetch_table row_inj (fun v : Fin A.r × LiftIndex j p => A.row v.1 v.2) (i,x)
  rw [hw]

theorem produce (C : Train K n w p) (S : Finset I) (A : Frame K j p) (h : Chain P S C A)
    (hw : ∀ a ≤ w.length, C.bond a ≤ N) (hd : ∀ i, n i ≤ N) :
    ∃ t : List (Raw K j), Pass S C t ∧ readFrame p (t.getD 0 default) = A ∧
      ∀ R ∈ t, Limits P N R := by
  have hp : p ≤ N := by simpa only [Train.bond] using hw 0 (Nat.zero_le _)
  induction C with
  | nil =>
    rw [Chain] at h
    let R := store A []
    have he : readFrame 1 R = A := read_store _ _
    have ht : terminal R = true := by
      rw [terminal_iff,he]
      exact h.2
    refine ⟨[R],?_,by rw [List.getD_cons_zero]; exact he,?_⟩
    · exact ⟨rfl,by simpa only [List.length_nil,List.getD_cons_zero] using ht,by simp⟩
    · simp only [List.mem_singleton]
      rintro x rfl
      exact store_limits A h.1 hp [] (Nat.zero_le _) (by simp)
  | @cons i v p q G C ih =>
    rw [Chain] at h
    obtain ⟨ha,B,hb,hm⟩ := h
    have hw' : ∀ a ≤ v.length, C.bond a ≤ N :=
      fun a h => hw (a+1) (Nat.succ_le_succ h)
    have hq : q ≤ N := by simpa only [Train.bond] using hw' 0 (Nat.zero_le _)
    obtain ⟨t,ht,he,hl⟩ := ih B hb hw' hq
    rw [← he] at hm hb
    obtain ⟨R,hr,hs,hu⟩ := write_link A _ G _ hp hq (hd i) ha (chain_bound hb) hm
    refine ⟨R::t,(pass_cons _ _ _ _ _).mpr ⟨hu,ht⟩,?_,?_⟩
    · rw [List.getD_cons_zero,hr]
    · simpa using And.intro hs hl

theorem produce_cut (X : Input K) (u : List (Fin X.d)) (b : ℕ)
    (h : Certified P X.train u.toFinset (b+1))
    (hw : ∀ a ≤ (List.finRange X.d).length, X.train.bond a ≤ N)
    (hd : ∀ i, X.n i ≤ N) (hx : X.d ≤ N) :
    ∃ t : List (Raw K (b+1)), sweep (Flat.data X.train) (u.map Fin.val) t = true ∧
      t.length ≤ N+1 ∧ ∀ R ∈ t, Limits P N R := by
  obtain ⟨A,hA,hi⟩ := h
  obtain ⟨t,ht,he,hl⟩ := produce _ _ A hA hw hd
  refine ⟨t,(sweep_iff _ _ _).mpr ⟨?_,ht⟩,?_,hl⟩
  · rw [initial_iff,he]
    exact hi
  · rw [ht.1,List.length_finRange]
    exact Nat.succ_le_succ hx

end TTOrder.Local
