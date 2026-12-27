module

public import TTOrder.Cost.FlatHigh.Moves

/-! The inner bounded loop implements the walk through rank four.
Only a trial reaching rank three or the target produces an output. -/

@[expose] public section
namespace TTOrder.FlatHigh
open Queue FlatBook

variable {I : Type} [DecidableEq I] {v : View I} {rank : Finset I → ℕ} {r : Word → ℕ}

def chunk (v : View I) (w : Word) (s : High.Segment I) : State :=
  (w ++ s.1.map v.name,v.key s.2)

theorem prepend_key (v : View I) (w : Word) (x : I) (s : Option (High.Segment I)) :
    (High.prepend x s).map (chunk v w) = s.map (chunk v (w ++ [v.name x])) := by
  cases s <;> simp [High.prepend,chunk]

theorem scan_rank {G P : Finset I} {x : I} {k : ℕ}
    (hx : (x,k) ∈ (High.scan G P v.order).run rank) :
    min (rank (insert x P)) 5 = k := by
  obtain ⟨_,_,he,hle⟩ := High.mem_scan.mp hx
  dsimp only at he hle
  omega

theorem through_key (h : ∀ S, r (v.key S) = min (rank S) 5) (G P : Finset I) (n : ℕ) (w : Word) :
    through (ground v) r (v.key G) n (w,v.key P) =
      (((High.throughFour v.order G n P (min (rank P) 5)).run rank).map (chunk v w)).toList := by
  induction n generalizing P w with
  | zero =>
    simp only [through,repeatStep,done_key h,High.throughFour,High.Query.run]
    split <;> simp [chunk]
  | succ n ih =>
    rw [High.throughFour]
    by_cases hd : P = G ∨ min (rank P) 5 = 3
    · have he := (done_key h G P).mpr hd
      rw [through,tick_stop _ _ _ _ (.inl he),ite_eq_left hd]
      simp [he,High.Query.run,chunk]
    rw [ite_eq_right hd,High.Query.run_bind]
    cases hm : (High.scan G P v.order).run rank with
    | nil =>
      have he : moves (ground v) r (v.key G) (v.key P) = [] := by rw [moves_key h,hm]; rfl
      rw [through,tick_stop _ _ _ _ (.inr he)]
      simp [done_key h,hd,High.Query.run]
    | cons a ys =>
      obtain ⟨x,k⟩ := a
      have hk := scan_rank (v := v) (rank := rank) (G := G) (P := P) (x := x) (k := k)
        (by rw [hm]; exact List.mem_cons_self)
      rw [through,repeatStep,tick_go h hd hm]
      change through (ground v) r (v.key G) n (w ++ [v.name x],v.key (insert x P)) =
        ((((High.throughFour v.order G n (insert x P) k).map (High.prepend x)).run rank).map
          (chunk v w)).toList
      rw [ih,hk,High.Query.run_map,prepend_key]

theorem trial_key (h : ∀ S, r (v.key S) = min (rank S) 5) (G P : Finset I) {a : I × ℕ}
    (ha : a ∈ (High.scan G P v.order).run rank) :
    trial (ground v) r (v.key G) (v.key P) (v.name a.1) =
      (((High.trial v.order G P a).run rank).map (chunk v [])).toList := by
  obtain ⟨x,k⟩ := a
  rw [trial,add_key,through_key h,High.trial,High.Query.run_map,prepend_key]
  simp only [scan_rank ha,ground,List.length_map,List.nil_append]

theorem attempts_key (h : ∀ S, r (v.key S) = min (rank S) 5) (G P : Finset I) :
    (attempts (ground v) r (v.key G) (v.key P)).head? =
      ((High.segment v.order G P).run rank).map (chunk v []) := by
  rw [attempts,moves_key h,High.segment,High.Query.run_bind]
  suffices aux : ∀ l : List (I × ℕ), (∀ a ∈ l, a ∈ (High.scan G P v.order).run rank) →
      ((names v l).flatMap (trial (ground v) r (v.key G) (v.key P))).head? =
        ((High.Query.tryList (High.trial v.order G P) l).run rank).map (chunk v []) from
    aux _ (fun _ ha => ha)
  intro l
  induction l with
  | nil => intro; rfl
  | cons a l ih =>
    intro hl
    rw [names,List.map_cons,List.flatMap_cons,trial_key h _ _ (hl a List.mem_cons_self),
      High.Query.tryList,High.Query.run_bind]
    cases (High.trial v.order G P a).run rank with
    | none => exact ih (fun b hb => hl b (List.mem_cons_of_mem _ hb))
    | some p => rfl

end TTOrder.FlatHigh
