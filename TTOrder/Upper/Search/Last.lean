module

public import TTOrder.Upper.High
public import TTOrder.Upper.Repair.Length

/-! Last-axis trials and the complete single-axis projection test. -/

@[expose] public section
namespace TTOrder.Search

open Finset

variable {I : Type} [DecidableEq I] {r : Finset I → ℕ} {w : List I} {J S : Finset I} {i : I}

theorem append_last (hg : r S ≤ 4) (hi : i ∈ S \ J)
    (h : Walk r 4 J (S.erase i) w) : Walk r 4 J S (w ++ [i]) := by
  have his := (mem_sdiff.mp hi).1
  refine walk_append h ⟨erase_subset _ _,by simp,?_,?_⟩
  · ext x
    by_cases he : x = i
    · simp [he,his]
    · simp [he]
  · intro t _
    cases t with
    | zero => simpa [cutAt] using High.walk_finish h
    | succ t => simpa [cutAt,insert_erase his] using hg

theorem last_move (h : Reach r 4 J S) (hne : S ≠ J) :
    ∃ i ∈ S \ J, Reach r 4 J (S.erase i) := by
  obtain ⟨w,hw⟩ := h
  induction w using List.reverseRecOn with
  | nil => exact (hne (by simpa [cutAt] using hw.last.symm)).elim
  | append_singleton u i =>
    have hi := (hw.mem i).mp (by simp)
    have hn : i ∉ u := by
      intro he
      exact (List.nodup_append.mp hw.2.1).2.2 i he i (by simp) rfl
    have eq : J ∪ u.toFinset = S.erase i := by
      ext x
      have hx := hw.mem x
      simp only [mem_union,List.mem_toFinset,List.mem_append,List.mem_singleton,mem_erase] at hx ⊢
      by_cases he : x = i
      · simp [he,hi.2,hn]
      have hs : x ∈ J → x ∈ S := fun h => hw.1 h
      tauto
    exact ⟨i,mem_sdiff.mpr hi,u,eq ▸ (walk_split hw).1⟩

variable [Fintype I] {K : Type} [Field K] {n : I → ℕ} {T : Tensor K n}

theorem single (hj : J ⊆ S) (hg : cutRank T S ≤ 4) (hi : i ∈ S \ J)
    (he : partialRank T (S.erase i) Sᶜ = cutRank T (S.erase i)) :
    Reach (cutRank T) 4 J S ↔ Reach (cutRank T) 4 J (S.erase i) := by
  have hin := mem_sdiff.mp hi
  have hsub : J ⊆ S.erase i := subset_erase.mpr ⟨hj,hin.2⟩
  constructor
  · rintro ⟨w,h⟩
    have hd : Disjoint (S.erase i) Sᶜ := disjoint_compl_right.mono_left (erase_subset _ _)
    rw [partialRank,dite_eq_left hd] at he
    exact ⟨_,project_walk (RingHom.id K) hsub (erase_subset _ _) he h⟩
  · rintro ⟨w,h⟩
    exact ⟨_,append_last hg hi h⟩

end TTOrder.Search
