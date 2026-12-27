module

public import TTOrder.Cost.FlatHigh.Trial

/-! The high-interval solver on lists simulates the existing search
query by query up to recomputation of cached ranks. -/

@[expose] public section
namespace TTOrder.FlatHigh
open Queue FlatBook

variable {I : Type} [DecidableEq I] {v : View I} {rank : Finset I → ℕ} {r : Word → ℕ}

theorem phase_finish (g : Word) (r : Word → ℕ) (G w : Word) :
    phase g r G (w,G) = (w,G) := by simp [phase]

theorem phase_fail (h : ∀ S, r (v.key S) = min (rank S) 5) (G P : Finset I)
    (hs : (High.segment v.order G P).run rank = none) (w : Word) :
    phase (ground v) r (v.key G) (w,v.key P) = (w,v.key P) := by
  simp [phase,List.headD_eq_head?_getD,attempts_key h,hs]

theorem phase_go (h : ∀ S, r (v.key S) = min (rank S) 5) {G P : Finset I}
    {u : List I} {Y : Finset I} (hn : P ≠ G)
    (hs : (High.segment v.order G P).run rank = some (u,Y)) (w : Word) :
    phase (ground v) r (v.key G) (w,v.key P) = (w ++ u.map v.name,v.key Y) := by
  simp [phase,List.headD_eq_head?_getD,attempts_key h,hs,v.inj.eq_iff,hn,chunk]

theorem phases_key (h : ∀ S, r (v.key S) = min (rank S) 5) (G P : Finset I) (n : ℕ) (w : Word) :
    phases (ground v) r (v.key G) n (w,v.key P) =
      (((High.phases v.order G n P).run rank).map fun u => w ++ u.map v.name).toList := by
  induction n generalizing P w with
  | zero =>
    simp only [phases,repeatStep,decide_eq_true_eq,v.inj.eq_iff,High.phases,High.Query.run]
    split <;> simp
  | succ n ih =>
    rw [High.phases]
    by_cases hn : P = G
    · subst P
      rw [phases,repeat_fixed (phase_finish _ _ _ _)]
      simp [High.Query.run]
    rw [ite_eq_right hn,High.Query.run_bind]
    cases hs : (High.segment v.order G P).run rank with
    | none =>
      rw [phases,repeat_fixed (phase_fail h G P hs w)]
      simp [v.inj.eq_iff,hn,High.Query.run]
    | some s =>
      obtain ⟨u,Y⟩ := s
      rw [phases,repeatStep,phase_go h hn hs]
      change phases (ground v) r (v.key G) n (w ++ u.map v.name,v.key Y) =
        ((((High.phases v.order G n Y).map fun a => a.map (u ++ ·)).run rank).map
          fun z => w ++ z.map v.name).toList
      rw [ih,High.Query.run_map]
      cases (High.phases v.order G n Y).run rank <;> simp

theorem solve_key (h : ∀ S, r (v.key S) = min (rank S) 5) (J G : Finset I) :
    solve (ground v) r (v.key J) (v.key G) =
      word v ((High.search v.order G J).run rank) := by
  simp only [solve,Bool.and_eq_true,contained_key,decide_eq_true_eq,h,High.search]
  by_cases hs : J ⊆ G
  · rw [ite_eq_left hs,High.Query.run]
    by_cases hr : min (rank J) 5 ≤ 4
    · rw [ite_eq_left ⟨hs,hr⟩,ite_eq_left hr,phases_key h]
      simp [word,ground]
    simp [hr,word,High.Query.run]
  simp [hs,word,High.Query.run]

theorem solve_correct {J G : Finset I}
    (h : ∀ S, r (v.key S) = min (rank S) 5) (hrules : HighRules rank J G) :
    ∃ o, Search.Correct rank J G o ∧
      solve (v.order.map v.name) r (v.key J) (v.key G) = word v o := by
  have hc : G \ J ⊆ v.order.toFinset := fun i _ => List.mem_toFinset.mpr (v.cover i)
  obtain ⟨hs,hc,_⟩ := solve_high_list hrules hc
  exact ⟨_,⟨hs,hc⟩,solve_key h J G⟩

end TTOrder.FlatHigh
