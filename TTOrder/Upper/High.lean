module

public import TTOrder.Upper.High.Complete
public import TTOrder.Upper.High.Count

/-! High intervals (§3). A deterministic adaptive query tree constructs
a walk or certifies failure. Its query bound includes the starting cut.
No evaluation-cost bound for an individual rank query is asserted here. -/

@[expose] public section
namespace TTOrder

variable {I : Type} {r : Finset I → ℕ} {J G : Finset I}

section
variable [DecidableEq I] {axes : List I}

/-- An arbitrary fixed enumeration covering the interval suffices. -/
theorem solve_high_list (rules : HighRules r J G) (hc : G \ J ⊆ axes.toFinset) :
    (∀ w, (High.search axes G J).run r = some w → Walk r 4 J G w) ∧
    ((High.search axes G J).run r = none ↔ ¬ Reach r 4 J G) ∧
    (High.search axes G J).tests r ≤ axes.length ^ 4 + 1 := by
  refine ⟨fun _ => High.search_sound, ⟨fun he sol => High.search_complete rules hc sol he, ?_⟩,
    High.search_tests r axes G J⟩
  intro hn
  cases he : (High.search axes G J).run r with
  | none => rfl
  | some w => exact (hn ⟨w, High.search_sound he⟩).elim

/-- When the interval is solvable, the returned word itself witnesses it. -/
theorem high_reconstruct (rules : HighRules r J G) (hc : G \ J ⊆ axes.toFinset)
    (sol : Reach r 4 J G) :
    ∃ w, (High.search axes G J).run r = some w ∧ Walk r 4 J G w := by
  obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp
    (Option.isSome_iff_ne_none.mpr (High.search_complete rules hc sol))
  exact ⟨w, hw, High.search_sound hw⟩

end

variable [LinearOrder I]

/-- Canonical enumeration for ordered axis labels. -/
def High.solver (J G : Finset I) : High.Query I (Option (List I)) :=
  High.search ((G \ J).sort (· ≤ ·)) G J

/-- Greedy search for an interval obeying the crossing estimates. On an
interval of d new axes it needs at most d⁴ + 1 capped rank queries. -/
theorem solve_high (rules : HighRules r J G) :
    (∀ w, (High.solver J G).run r = some w → Walk r 4 J G w) ∧
    ((High.solver J G).run r = none ↔ ¬ Reach r 4 J G) ∧
    (High.solver J G).tests r ≤ (G \ J).card ^ 4 + 1 := by
  simpa only [High.solver, Finset.length_sort] using
    (solve_high_list (axes := (G \ J).sort (· ≤ ·)) rules (by simp))

end TTOrder
