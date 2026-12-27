module

public import TTOrder.Cost.Low.Pair

/-! At width two a single search suffices. At width three, try all
ordered pairs in each component. A successful middle word extends by
the proposed endpoints without changing any other cut. -/

@[expose] public section
namespace TTOrder.Low
open Queue Finset

variable {I K : Type} [Fintype I] [DecidableEq I] [Field K]
  {n : I → ℕ} {T : Tensor K n} {C : Finset I} {i j : I}
  {v : View I} {read : Word → ℕ}

def Accurate (v : View I) (T : Tensor K n) (read : Word → ℕ) :=
  ∀ S, read (v.key S) = min (cutRank T S) 5

omit [Fintype I] in
theorem Accurate.probe_eq (h : Accurate v T read) (b : ℕ) (S : Finset I) :
    probe b read (v.key S) = min (shift b (cutRank T) S) 5 := by
  rw [probe,h,shift]
  omega

theorem Accurate.two (h : Accurate v T read) (ht : T ≠ 0) (ho : HasOrder T 2) :
    ∃ w, w.map v.name = direct v.ground read ∧ Fits T 2 w := by
  obtain ⟨o,hc,he⟩ := FlatHigh.solve_correct (h.probe_eq 2) (whole_two ht)
  rw [show v.key ∅ = [] by simp [View.key],FlatBook.ground_key] at he
  cases o with
  | none => exact (hc.2.mp rfl ((reach (by decide : 2 ≤ 4)).mpr
      ((reach_univ_iff T (by decide : 1 ≤ 2)).mpr ho))).elim
  | some w =>
    refine ⟨w,?_,(walk_univ_iff T (by decide : 1 ≤ 2)).mp
      ((walk (by decide : 2 ≤ 4)).mp (hc.1 w rfl))⟩
    unfold direct View.ground
    unfold FlatBook.ground at he
    rw [he]
    rfl

variable [Infinite K]

theorem Accurate.pair_spec (h : Accurate v T read) (hc : C ∈ components T)
    (hi : i ∈ C) (hj : j ∈ C) (hij : i ≠ j) :
    ∃ o, Search.Correct (shift 3 (cutRank T)) {i} (C.erase j) o ∧
      pair v.ground read (v.key C) (v.name i) (v.name j) =
        (word v o).map (fun w => v.name i :: w ++ [v.name j]) := by
  have hh : SameComponent T i j := mem_component.mp ((component_of_mem hc hi).symm ▸ hj)
  obtain ⟨o,hq,he⟩ := FlatHigh.solve_correct (h.probe_eq 3)
    (endpoints (by decide) (by decide) hij hh hi)
  refine ⟨o,hq,?_⟩
  rw [pair,View.ground,ite_eq_right (mt of_decide_eq_true (show v.name i ≠ v.name j from fun he => hij (v.name.injective he))),drop_eq,
    ← FlatBook.singleton v i,he]

theorem Accurate.pair_sound (h : Accurate v T read) (ht : T ≠ 0) (hc : C ∈ components T)
    (hi : i ∈ C) (hj : j ∈ C) {y : Word}
    (hy : y ∈ pair v.ground read (v.key C) (v.name i) (v.name j)) :
    ∃ w, Walk (cutRank T) 3 ∅ C w ∧ w.map v.name = y := by
  by_cases hij : i = j
  · simp [pair,hij] at hy
  obtain ⟨o,hq,he⟩ := h.pair_spec hc hi hj hij
  rw [he] at hy
  cases o with
  | none => contradiction
  | some w =>
    have hw := (walk (by decide : 3 ≤ 4)).mp (hq.1 w rfl)
    have h0 := (cutRank_empty_le_one T).trans (by decide : 1 ≤ 3)
    refine ⟨_,join hj h0 ((component_rank ht hc).trans_le (by decide)) hw,?_⟩
    simpa [word,eq_comm] using hy

theorem Accurate.nonempty (h : Accurate v T read) (hc : C ∈ components T)
    (hr : Reach (cutRank T) 3 ∅ C) : candidates v.ground read (v.key C) ≠ [] := by
  rw [candidates,v.length]
  split
  · simp
  next hs =>
    obtain ⟨i,hi,j,hj,hij,hw⟩ := ends (by simp at hs; omega) hr
    obtain ⟨o,hq,he⟩ := h.pair_spec hc hi hj hij
    cases o with
    | none => exact (hq.2.mp rfl ((reach (by decide : 3 ≤ 4)).mpr hw)).elim
    | some w =>
      exact List.ne_nil_of_mem (a := v.name i :: w.map v.name ++ [v.name j])
        (List.mem_flatMap.mpr ⟨_,(v.mem C i).mpr hi,List.mem_flatMap.mpr
          ⟨_,(v.mem C j).mpr hj,by simp [he,word]⟩⟩)

theorem Accurate.three (h : Accurate v T read) (ht : T ≠ 0) (hc : C ∈ components T)
    (hr : Reach (cutRank T) 3 ∅ C) :
    ∃ w, Walk (cutRank T) 3 ∅ C w ∧ w.map v.name = choose v.ground read (v.key C) := by
  have hy : choose v.ground read (v.key C) ∈ candidates v.ground read (v.key C) := by
    have hx := List.length_pos_iff.mpr (h.nonempty hc hr)
    rw [choose,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hx,Option.getD_some]
    exact List.getElem_mem _
  by_cases hs : C.card ≤ 1
  · obtain ⟨i,he⟩ := card_eq_one.mp (hs.antisymm (card_pos.mpr (component_nonempty hc)))
    have hy' : choose v.ground read (v.key C) = [v.name i] := by
      rw [candidates,v.length,ite_eq_left (decide_eq_true hs),List.mem_singleton] at hy
      exact hy.trans (he ▸ FlatBook.singleton v i)
    obtain ⟨w,hw⟩ := hr
    have hh : w.toFinset = {i} := by simpa [he] using hw.2.2.1
    have hl : w.length = 1 := by rw [← List.toFinset_card_of_nodup hw.2.1,hh,card_singleton]
    obtain ⟨j,rfl⟩ := List.length_eq_one_iff.mp hl
    simp at hh
    exact ⟨[j],hw,by simp [hy',hh]⟩
  rw [candidates,v.length,ite_eq_right (mt of_decide_eq_true hs)] at hy
  obtain ⟨x,hx,hy⟩ := List.mem_flatMap.mp hy
  obtain ⟨i,hi,rfl⟩ := key_member v C hx
  obtain ⟨y,hy,hm⟩ := List.mem_flatMap.mp hy
  obtain ⟨j,hj,rfl⟩ := key_member v C hy
  exact h.pair_sound ht hc hi hj hm

end TTOrder.Low
