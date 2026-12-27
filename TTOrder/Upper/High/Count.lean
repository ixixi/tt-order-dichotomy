module

public import TTOrder.Upper.High.Algorithm

/-! A uniform bound on rank queries, independent of solvability and of
the crossing assumptions. Each scan caches the successful ranks. -/

@[expose] public section
namespace TTOrder.High

variable {I : Type} [DecidableEq I] (r : Finset I → ℕ) (axes : List I)
  (G P : Finset I)

theorem scan_tests : (scan G P axes).tests r ≤ axes.length := by
  induction axes with
  | nil => exact le_rfl
  | cons x xs ih =>
    rw [scan, List.length_cons]
    split
    · rw [Query.tests, Query.tests_map]; omega
    · omega

theorem scan_length : ((scan G P axes).run r).length ≤ axes.length := by
  induction axes with
  | nil => exact le_rfl
  | cons x xs ih =>
    rw [scan, List.length_cons]
    split
    · rw [Query.run, Query.run_map]
      unfold place
      split_ifs <;> (try simp only [List.length_cons, List.length_append, List.length_nil]) <;> omega
    · exact ih.trans (Nat.le_succ _)

theorem throughFour_tests (n k : ℕ) :
    (throughFour axes G n P k).tests r ≤ n * axes.length := by
  induction n generalizing P k with
  | zero => simp [throughFour, Query.tests]
  | succ n ih =>
    rw [throughFour, Nat.succ_mul]
    split
    · exact Nat.zero_le _
    · rw [Query.tests_bind, Nat.add_comm]
      refine Nat.add_le_add ?_ (scan_tests r axes G P)
      cases (scan G P axes).run r with
      | nil => exact Nat.zero_le _
      | cons a xs =>
        rw [Query.tests_map]
        exact ih _ _

private theorem cubic (d : ℕ) : d + d * ((d - 1) * d) ≤ d ^ 3 := by
  cases d with
  | zero => decide
  | succ n =>
    rw [Nat.succ_sub_one, Nat.pow_succ', Nat.pow_two]
    conv_lhs => lhs; rw [← Nat.mul_one (n+1)]
    rw [← Nat.left_distrib]
    apply Nat.mul_le_mul_left
    rw [Nat.succ_mul]
    omega

/-- One scan, then at most d trials of at most d-1 more scans. -/
theorem segment_tests : (segment axes G P).tests r ≤ axes.length ^ 3 := by
  rw [segment, Query.tests_bind]
  refine le_trans (Nat.add_le_add (scan_tests r axes G P) ?_) (cubic axes.length)
  refine le_trans (Query.tryList_tests ?_) (Nat.mul_le_mul_right _ (scan_length r axes G P))
  intro a
  rw [trial, Query.tests_map]
  exact throughFour_tests r axes G _ _ _

theorem phases_tests (n : ℕ) : (phases axes G n P).tests r ≤ n * axes.length ^ 3 := by
  induction n generalizing P with
  | zero => simp [phases, Query.tests]
  | succ n ih =>
    rw [phases, Nat.succ_mul]
    split
    · exact Nat.zero_le _
    · rw [Query.tests_bind, Nat.add_comm]
      refine Nat.add_le_add ?_ (segment_tests r axes G P)
      cases (segment axes G P).run r with
      | none => exact Nat.zero_le _
      | some a =>
        rw [Query.tests_map]
        exact ih _

/-- At most d⁴ rank queries in the search plus one for the starting cut. -/
theorem search_tests : (search axes G P).tests r ≤ axes.length ^ 4 + 1 := by
  rw [search]
  split
  · rw [Query.tests, Nat.pow_succ']
    apply Nat.add_le_add_right
    split
    · exact phases_tests r axes G P _
    · exact Nat.zero_le _
  · exact Nat.zero_le _

end TTOrder.High
