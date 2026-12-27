module

public import TTOrder.Cost.Low.Shift
public import TTOrder.Cost.FlatHigh
public import TTOrder.Cost.Queue.Gate

/-! A path on a component of size at least two has distinct first
and last axes. Its middle part is a high interval after a unit shift. -/

@[expose] public section
namespace TTOrder.Low
open Finset Queue

variable {I K : Type} [Fintype I] [DecidableEq I] [Field K]
  {n : I → ℕ} {T : Tensor K n} {b : ℕ} {J S C : Finset I} {i j : I} {w : List I}
  {r : Finset I → ℕ}

omit [Fintype I] in
theorem strip (hw : Walk r b ∅ C (i :: w ++ [j])) :
    i ∈ C ∧ j ∈ C ∧ i ≠ j ∧ Walk r b {i} (C.erase j) w := by
  have hi := ((hw.mem i).mp (by simp)).1
  have hj := ((hw.mem j).mp (by simp)).1
  have hu : j ∉ i :: w := fun h =>
    (List.nodup_append.mp hw.2.1).2.2 j h j (by simp) rfl
  have e : ∅ ∪ (i::w).toFinset = C.erase j := by
    ext x
    have hx := hw.mem x
    by_cases hxj : x = j
    · simpa [hxj] using hu
    · simp only [List.mem_append,List.mem_singleton,hxj,or_false,notMem_empty,not_false_eq_true,
        and_true] at hx
      simpa [hxj] using hx
  have hw' := (walk_split hw).1
  rw [e] at hw'
  have hh := (walk_split (u := [i]) (v := w) hw').2
  exact ⟨hi,hj,by rintro rfl; exact hu List.mem_cons_self,by simpa using hh⟩

omit [Fintype I] in
theorem ends (hc : 2 ≤ C.card) (h : Reach r b ∅ C) :
    ∃ i ∈ C, ∃ j ∈ C, i ≠ j ∧ Reach r b {i} (C.erase j) := by
  obtain ⟨u,hu⟩ := h
  have hl : u.length = C.card := by
    rw [← List.toFinset_card_of_nodup hu.2.1,hu.2.2.1,sdiff_empty]
  cases u with
  | nil => simp at hl; omega
  | cons i t =>
    induction t using List.reverseRecOn with
    | nil => simp at hl; omega
    | append_singleton t j _ =>
      obtain ⟨hi,hj,he,hw⟩ := strip (w := t) hu
      exact ⟨i,hi,j,hj,he,_,hw⟩

omit [Fintype I] in
theorem join (hj : j ∈ C) (hz : r ∅ ≤ b) (hc : r C ≤ b)
    (hw : Walk r b {i} (C.erase j) w) : Walk r b ∅ C (i :: w ++ [j]) := by
  have hl : Walk r b ∅ {i} [i] := by
    refine ⟨empty_subset _,by simp,by simp,?_⟩
    intro t ht
    have hh := hw.2.2.2 0 (Nat.zero_le _)
    cases t <;> simp_all [cutAt]
  have hr : Walk r b (C.erase j) C [j] := by
    refine ⟨erase_subset _ _,by simp,?_,?_⟩
    · ext x
      by_cases e : x = j <;> simp [e,hj]
    intro t _
    have hh := hw.2.2.2 w.length le_rfl
    rw [hw.last] at hh
    cases t <;> simp [cutAt,insert_erase hj,hh,hc]
  exact walk_append (walk_append hl hw) hr

def probe (b : ℕ) (read : Word → ℕ) (S : Word) := min (read S + (4-b)) 5

def pair (g : Word) (read : Word → ℕ) (C : Word) (i j : ℕ) : Batch :=
  if decide (i = j) then [] else
    (FlatHigh.solve g (probe 3 read) [i] (dropOne C j)).map fun u => i :: u ++ [j]

def candidates (g : Word) (read : Word → ℕ) (C : Word) : Batch :=
  if decide (C.length ≤ 1) then [C] else C.flatMap fun i => C.flatMap (pair g read C i)

def choose (g : Word) (read : Word → ℕ) (C : Word) :=
  (candidates g read C).getD 0 []

def direct (g : Word) (read : Word → ℕ) :=
  (FlatHigh.solve g (probe 2 read) [] g).getD 0 []

end TTOrder.Low
