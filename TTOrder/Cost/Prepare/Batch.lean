module

public import TTOrder.Cost.Prepare.Read

/-! Materialize every auxiliary answer exactly once, then use that
same table both for selecting a block and for inserting it into a path. -/

@[expose] public section
namespace TTOrder.Prepare
open Search Finset Product Selection Repair Module

variable {I K A : Type} [DecidableEq I]

def snapshot (u : List A) (f : Finset I → A → Option (List I) × ℕ) :
    List (Finset I) → Observations I × ℕ
  | [] => (fun _ => [],0)
  | B::l =>
    let p := snapshot u f l
    let v := u.map (f B)
    (Function.update p.1 B (v.map Prod.fst), (v.map Prod.snd).sum + p.2)

theorem snapshot_spec (u : List A) (f : Finset I → A → Option (List I) × ℕ)
    (q : Finset I → A → Option (List I)) {l : List (Finset I)} {c : ℕ}
    (h : ∀ B ∈ l, ∀ t ∈ u, (f B t).1 = q B t ∧ (f B t).2 ≤ c) :
    (∀ B ∈ l, (snapshot u f l).1 B = u.map (q B)) ∧
    (snapshot u f l).2 ≤ l.length*u.length*c := by
  induction l with
  | nil => simp [snapshot]
  | cons B l ih =>
    obtain ⟨he,hc⟩ := ih (fun X hx => h X (List.mem_cons_of_mem _ hx))
    rw [snapshot]
    dsimp only
    refine ⟨?_,?_⟩
    · intro X hx
      by_cases e : X = B
      · subst X
        rw [Function.update_self,List.map_map]
        exact List.map_congr_left (fun t ht => (h B List.mem_cons_self t ht).1)
      · rw [Function.update_of_ne e]
        exact he _ ((List.mem_cons.mp hx).resolve_left e)
    · have hb := List.sum_le_length_nsmul ((u.map (f B)).map Prod.snd) c (by
        intro i hi
        obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hi
        obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hx
        exact (h B List.mem_cons_self t ht).2)
      rw [List.length_map,List.length_map,smul_eq_mul] at hb
      rw [List.length_cons,Nat.succ_mul,add_mul,Nat.add_comm (l.length*u.length*c)]
      exact Nat.add_le_add hb hc

variable [Field K] [Fintype I] [DecidableEq K] {n : I → ℕ} {w : List I}
  {L R S J : Finset I} {j : ℕ} {F : Finset (Finset I)} {l : List (Finset I)}
  (C : Train K n w 1) (P : Pivot C.eval L R j) (m : Memo I) (v : Values I)

noncomputable def dispatch (U : Subalgebra K (Matrix (Fin j) (Fin j) K))
    (r : ℕ) (l : List (Finset I)) (S : Finset I) : Node I × ℕ :=
  if 4 ≤ r then (stop I,0)
  else
    let a := snapshot (labels U) (read C P m v l.toFinset) l
    (pick (Fintype.card I) l a.1 S,a.2)

def batchOps (d a D W : ℕ) := 72 * ∑ j ∈ range 5, auxOps d a j D W

variable {D W : ℕ}
  {P' : Pivot C.eval (outer C.eval L R S) Sᶜ (cutRank C.eval S)}
  {U : Subalgebra K (Matrix (Fin (cutRank C.eval S)) (Fin (cutRank C.eval S)) K)}

theorem dispatch_spec (hf : UniformFamily P'.V (family C.eval L R S) F U)
    (hl : l.toFinset = F) (hnl : l.Nodup)
    (hv : finrank K U = 2 → Lookup C.eval m v F)
    (hn : w.Nodup) (ha : w.toFinset = univ) (hw : C.Bounded W) (hd : ∀ i ∈ w, n i ≤ D)
    (hx : Witness C.eval L R S) (hj : J ⊆ L) (hs : Window.NoSingle C.eval J S)
    (H : Finset I) (k : ℕ) :
    let out := dispatch C P' m v U (finrank K U) l S
    Rule C.eval m J H S k out.1 ∧ out.2 ≤ batchOps (Fintype.card I) w.length D W := by
  classical
  rw [dispatch]
  split
  next h4 => exact ⟨.reject hx hj hs hf h4,Nat.zero_le _⟩
  next h =>
    have h3 : finrank K U ≤ 3 := by omega
    have hread (B) (hb : B ∈ F) := read_spec C m v hf h3 hv hb hn ha hw hd
    have he := snapshot_spec (labels U) (read C P' m v l.toFinset) (request hf m)
      (l := l) (c := auxOps (Fintype.card I) w.length (cutRank C.eval S) D W) (by
        rw [hl]
        exact fun B hb t _ => hread B (hl ▸ List.mem_toFinset.mpr hb) t)
    have hmatch : Matches hf m (labels U)
        (snapshot (labels U) (read C P' m v l.toFinset) l).1 :=
      fun B hb => he.1 B (List.mem_toFinset.mp (hl.symm ▸ hb))
    refine ⟨pick_rule hf m (labels U) _ (fun _ => List.mem_toFinset) hmatch hl
      (labels_full hf h3) h3 hx hj hs H k,he.2.trans ?_⟩
    apply Nat.mul_le_mul
    · rw [← List.toFinset_card_of_nodup hnl,hl]
      exact labels_size hf h3
    · exact single_le_sum (f := fun i => auxOps (Fintype.card I) w.length i D W)
        (fun _ _ => Nat.zero_le _) (mem_range.mpr (Nat.lt_succ_of_le hx.good))

end TTOrder.Prepare
