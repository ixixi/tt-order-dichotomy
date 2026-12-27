module

public import TTOrder.Cost.Path.Basic

/-! Tests along each path. Each edge is checked at its right endpoint.
At the right guard, color zero is the only possible incoming color. -/

@[expose] public section
namespace TTOrder.Path

variable {I : Instance} {x : Bits I} {c : Color} {t : Track I} {k : ℕ}

theorem last_slot (h : Valid3P I) : clockSlot I.B (clockSteps I - 1) = {0} :=
  clockSlot_last h

/-- The incident colors at a vertex are the incoming and outgoing
step colors. This includes both colors at a separator. -/
theorem matched_iff (hk : k ≤ steps I t) :
    Matched I c (vertexAt I t k hk) ↔ c ∈ before I t k ∨ c ∈ after I t k := by
  constructor
  · rintro ⟨⟨⟨⟨u,p⟩,hp⟩,b⟩,he⟩
    have hu := congrArg vertexTrack he
    have hv := congrArg vertexPos he
    simp only [edgeEnd,stepEnd,vertexTrack_at] at hu
    subst u
    simp only [edgeEnd,stepEnd,vertexPos_at] at hv
    subst k
    cases b
    · right
      rw [after,Bool.toNat_false,Nat.add_zero,ite_eq_left p.isLt]
      exact hp
    left
    rw [before,Bool.toNat_true,ite_eq_right (Nat.succ_ne_zero _),Nat.add_sub_cancel]
    exact hp
  rintro (h|h)
  · by_cases h0 : k = 0
    · simp [before,h0] at h
    rw [before,ite_eq_right h0] at h
    let p : Fin (steps I t) := ⟨k-1,by omega⟩
    refine ⟨(⟨⟨t,p⟩,h⟩,true),?_⟩
    simp only [edgeEnd,stepEnd,p,Bool.toNat_true,Nat.sub_add_cancel (by omega : 1 ≤ k)]
  · by_cases hl : k < steps I t
    · rw [after,ite_eq_left hl] at h
      exact ⟨(⟨⟨t,⟨k,hl⟩⟩,h⟩,false),rfl⟩
    simp [after,hl] at h

theorem value_step (hs : Sector c x) (hk : k < steps I t)
    (hc : c ∈ stepWord I t k) :
    value x t (k+1) = partnerBit c (value x t k) := by
  rw [value,dite_eq_left (show k+1 ≤ steps I t from hk),value,dite_eq_left hk.le]
  exact hs.2.1 ⟨⟨t,⟨k,hk⟩⟩,hc⟩

private theorem clock_interior (hj : k < clockSteps I - 1) :
    vertexAt I none (k+1) (by simp only [steps]; omega) =
      .inl (.inl ⟨k,hj⟩) := by
  simp [vertexAt,show k+1 ≠ clockSteps I by omega]

theorem last_value (h : Valid3P I) (x : Bits I) :
    value x none (clockSteps I) = guardBit (endpointLabel x true) := by
  have hl := clockSteps_ge h
  simp [value,steps,vertexAt,show clockSteps I ≠ 0 by omega,vertexBit]

private theorem at_ordinary (hs : Sector c x) (hk : k ≤ steps I t)
    {v : Ordinary I} (hv : vertexAt I t k hk = .inl v) : Local x c t k := by
  constructor
  · intro hl
    by_cases h0 : k = 0
    · simp [before,h0] at hl
    rw [before,ite_eq_right h0] at hl
    have hp := value_step hs (show k-1 < steps I t by omega) hl
    rwa [Nat.sub_add_cancel (by omega : 1 ≤ k)] at hp
  · intro hl hr
    have hn : ¬ Matched I c (.inl v) := by
      rw [← hv,matched_iff hk]
      exact not_or.mpr ⟨hl,hr⟩
    rw [value,dite_eq_left hk,hv,vertexBit]
    exact hs.2.2 v hn

theorem along_of_sector (h : Valid3P I) (hs : Sector c x) : Along x c := by
  refine ⟨fun i k hk => ?_,fun j hj => ?_,?_⟩
  · exact at_ordinary hs (show k ≤ steps I (some i) from Nat.le_of_lt_succ hk)
      (v := .inr ⟨i,⟨k,hk⟩⟩) rfl
  · exact at_ordinary hs _ (clock_interior hj)
  · rintro rfl
    have hl := clockSteps_ge h
    have hm : (0 : Color) ∈ stepWord I none (clockSteps I - 1) := by
      simp [stepWord,last_slot h]
    have hp := value_step hs (show clockSteps I - 1 < steps I none by
      simp only [steps]; omega) hm
    rw [Nat.sub_add_cancel (by omega : 1 ≤ clockSteps I),last_value h] at hp
    exact hp

private theorem from_predecessor (hl : Local x c t (k+1))
    (hc : c ∈ stepWord I t k) :
    value x t (k+1) = partnerBit c (value x t k) := by
  have hn : c ∈ before I t (k+1) := by simpa [before]
  exact hl.1 hn

theorem along_step (h : Valid3P I) (ha : Along x c) (hk : k < steps I t)
    (hc : c ∈ stepWord I t k) :
    value x t (k+1) = partnerBit c (value x t k) := by
  cases t with
  | some i =>
    exact from_predecessor (ha.1 i (k+1) (Nat.succ_lt_succ hk)) hc
  | none =>
    change k < clockSteps I at hk
    by_cases hj : k < clockSteps I - 1
    · exact from_predecessor (ha.2.1 k hj) hc
    have hk' : k = clockSteps I - 1 := by omega
    have h0 : c = 0 := by
      simpa only [stepWord,hk',last_slot h,Finset.mem_singleton] using hc
    rw [show k+1 = clockSteps I by omega,last_value h,hk',ha.2.2 h0,h0]
    rfl

private theorem from_ordinary (hl : Local x c t k) (hk : k ≤ steps I t)
    {v : Ordinary I} (hv : vertexAt I t k hk = .inl v)
    (hm : ¬Matched I c (.inl v)) : c = neutral ∨ (x (.inl v)).val = c.val := by
  rw [← hv,matched_iff hk,not_or] at hm
  have he := hl.2 hm.1 hm.2
  rwa [value,dite_eq_left hk,hv,vertexBit] at he

theorem sector_iff (h : Valid3P I) (x : Bits I) (c : Color) :
    Sector c x ↔ (∀ s, guardColor (endpointLabel x s) = c) ∧ Along x c := by
  refine ⟨fun hs => ⟨hs.1,along_of_sector h hs⟩,?_⟩
  rintro ⟨hg,ha⟩
  refine ⟨hg,?_,?_⟩
  · rintro ⟨⟨t,p⟩,hp⟩
    have hx := along_step h ha p.isLt hp
    rw [value,dite_eq_left (show p.val+1 ≤ steps I t from p.isLt),
      value,dite_eq_left p.isLt.le] at hx
    exact hx
  · rintro (j|⟨i,p⟩) hm
    · exact from_ordinary (ha.2.1 _ j.isLt) _ (clock_interior j.isLt) hm
    exact from_ordinary (ha.1 i _ p.isLt) (Nat.le_of_lt_succ p.isLt) rfl hm

end TTOrder.Path
