module

public import TTOrder.Cost.Queue.Search
public import TTOrder.Upper.Search.Memo

/-! A stored answer need not be the witness chosen by an abstract
finite-set lookup. Represent any correct answer by an interval with
the same endpoints. The representation is used only in the proof. -/

@[expose] public section
namespace TTOrder.Queue

open Finset Search
variable {I K : Type} [DecidableEq I] [Fintype I] [Field K] {n : I → ℕ}
  {r : Finset I → ℕ} {J S G : Finset I} {o : Option (List I)} {w : List I}

def replay (J S : Finset I) (w : List I) : Node I :=
  if S = J then stop _ else step J fun _ => {w}

theorem legal (h : Walk r 4 J S w) : Valid r J S (replay J S w) := by
  rw [replay]
  split
  next he => exact stop_valid (.inl he)
  next he =>
    have hr : Reach r 4 J J := ⟨[],High.walk_nil (High.walk_start h)⟩
    apply step_valid _ le_rfl (ssubset_of_subset_of_ne h.1 (Ne.symm he)) (fun _ => hr)
    intro _ _
    have hl := h.length_bound
    simp only [card_singleton,mem_singleton,forall_eq,exists_eq_left]
    exact ⟨by omega,by omega,h⟩

theorem available (r : Finset I → ℕ) (J S : Finset I) :
    ∃ a : Node I, Valid r J S a ∧ a.children.card ≤ 1 := by
  by_cases he : Reach r 4 J S
  · obtain ⟨w,hw⟩ := he
    refine ⟨_,legal hw,?_⟩
    unfold replay
    split <;> simp [step,stop]
  · exact ⟨_,stop_valid (.inr he),Nat.zero_le _⟩

theorem recorded (h : Correct r J S o) :
    ∃ a : Node I, Valid r J S a ∧ a.children.card ≤ 1 ∧
      ∀ f u, lookup r J S a f = some u → o = some u := by
  classical
  cases o with
  | none =>
    have he := h.2.mp rfl
    refine ⟨_,stop_valid (.inr he),Nat.zero_le _,?_⟩
    intro f u hu
    unfold lookup at hu
    dsimp only at hu
    split at hu
    next hx => exact (he ⟨_,(mem_filter.mp hx.choose_spec).2⟩).elim
    contradiction
  | some w =>
    have hw := h.1 _ rfl
    refine ⟨_,legal hw,by unfold replay; split <;> simp [stop,step],?_⟩
    intro f u hu
    unfold lookup at hu
    dsimp only at hu
    split at hu
    next hx =>
      obtain rfl := Option.some.inj hu
      obtain ⟨hm,hy⟩ := mem_filter.mp hx.choose_spec
      rcases mem_insert.mp hm with he | he
      · have hj := hy.last
        rw [he] at hj
        simp [cutAt] at hj
        have hw' := hw.2.2.1
        rw [← hj,sdiff_self] at hw'
        have e : w = [] := by simpa using hw'
        rw [he,e]
      · obtain ⟨Y,hh,hf⟩ := mem_biUnion.mp he
        generalize hx.choose = u at hf ⊢
        cases hc : f Y with
        | none => simp [hc] at hf
        | some v =>
          by_cases e : S = J
          · simp [hc,replay,e,stop] at hf
          · simp [hc,replay,e,step] at hf
            exact congrArg some hf.symm
    contradiction

theorem replay_table (T : Tensor K n) (hj : J ⊆ G) (h : Correct (cutRank T) J G o) :
    ∃ a, BoundedTable T J G 180 a ∧ Search.run (cutRank T) J G a = o := by
  classical
  obtain ⟨b,hb,hc,hr⟩ := recorded h
  choose f hf using available (cutRank T) J
  let a := fun S => if S = G then b else f S
  have ha : Schedule (cutRank T) J G a := by
    refine ⟨hj,fun S _ _ => ?_⟩
    unfold a
    split
    · next he => exact he.symm ▸ hb
    · exact (hf _).1
  refine ⟨a,⟨ha,?_⟩,?_⟩
  · have e : forks a G = ∅ := by
      apply eq_empty_of_forall_notMem
      intro S hs
      have hlt := (mem_filter.mp hs).2
      unfold a at hlt
      split at hlt
      · exact (not_lt_of_ge hc) hlt
      · exact (not_lt_of_ge (hf S).2) hlt
    rw [e,card_empty]
    exact Nat.zero_le _
  · cases he : Search.run (cutRank T) J G a with
    | none => exact (h.2.mpr (ha.result.2.mp he)).symm
    | some w =>
      have hg : G ∈ layer a G G.card := mem_filter.mpr ⟨reached_root ..,rfl⟩
      have he' : a G = b := by simp [a]
      simp only [Search.run,cache,hg,ite_true,he'] at he
      exact (hr _ w he).symm

end TTOrder.Queue
