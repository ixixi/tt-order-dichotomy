module

public import TTOrder.Upper.High.Sound
public import TTOrder.Upper.High.Push

/-! Completeness of the greedy search under the crossing estimates. A
rank-three cut can always be used to restart, even when the trial that
found it departed from the original solution. -/

@[expose] public section
namespace TTOrder.High

variable {I : Type} [DecidableEq I] {r : Finset I → ℕ}
  {J G P Y : Finset I} {axes : List I} {n : ℕ}

theorem first_move (sol : Reach r 4 P G) (hne : P ≠ G) :
    ∃ x ∈ G \ P, Reach r 4 (insert x P) G := by
  obtain ⟨w, hw⟩ := sol
  cases w with
  | nil => exact (hne (by simpa [cutAt] using hw.last)).elim
  | cons x w =>
    have hx := (hw.mem x).mp List.mem_cons_self
    refine ⟨x, Finset.mem_sdiff.mpr hx, w, ?_⟩
    simpa using (walk_split (u := [x]) (v := w) hw).2

/-- A scan on a solvable nontrivial interval includes a move whose
successor is solvable. We do not need to identify this move in advance. -/
theorem scan_solution (sol : Reach r 4 P G) (hne : P ≠ G) (hc : G \ P ⊆ axes.toFinset) :
    ∃ a ∈ (scan G P axes).run r, Reach r 4 (insert a.1 P) G := by
  obtain ⟨x, hx, w, hw⟩ := first_move sol hne
  exact ⟨(x, r (insert x P)), mem_scan.mpr
    ⟨List.mem_toFinset.mp (hc hx), hx, rfl, walk_start hw⟩, w, hw⟩

private theorem fewer (hy : P ⊂ Y) (hg : Y ⊆ G) :
    (G \ Y).card < (G \ P).card := by
  rw [Finset.card_sdiff_of_subset hg, Finset.card_sdiff_of_subset (hy.1.trans hg)]
  have := Finset.card_lt_card hy
  have := Finset.card_le_card hg
  omega

private theorem covered (hc : G \ P ⊆ axes.toFinset) (hy : P ⊆ Y) :
    G \ Y ⊆ axes.toFinset :=
  (Finset.sdiff_subset_sdiff (Finset.Subset.refl G) hy).trans hc

private theorem no_more (hg : P ⊆ G) (hn : (G \ P).card ≤ 0) : P = G := by
  have he := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hn)
  exact Finset.Subset.antisymm hg (Finset.sdiff_eq_empty_iff_subset.mp he)

/-- Once a trial has a solvable current cut, its rank-four greedy steps
cannot get stuck before the next rank-three cut or the target. -/
theorem throughFour_complete (rules : HighRules r J G) (hp : J ⊆ P)
    (sol : Reach r 4 P G) (hc : G \ P ⊆ axes.toFinset) (hn : (G \ P).card ≤ n) :
    (throughFour axes G n P (r P)).run r ≠ none := by
  induction n generalizing P with
  | zero =>
    obtain ⟨w, hw⟩ := sol
    rw [throughFour, Query.run, ite_eq_left (.inl (no_more hw.1 hn))]
    simp
  | succ n ih =>
    rw [throughFour]
    split
    · simp [Query.run]
    · rename_i hstop
      obtain ⟨a, ha, _⟩ := scan_solution sol (mt Or.inl hstop) hc
      obtain ⟨w, hw⟩ := sol
      have h₀ := rules.lower P hp hw.1
      have h₁ := walk_start hw
      have hr : r P = 4 := by have := mt Or.inr hstop; omega
      rw [Query.run_bind]
      cases he : (scan G P axes).run r with
      | nil => simp [he] at ha
      | cons b ys =>
        have hb : b ∈ (scan G P axes).run r := by rw [he]; exact List.mem_cons_self
        obtain ⟨_, hx, ht, hk⟩ := mem_scan.mp hb
        have hsol := push_step rules ⟨w, hw⟩ hp hx hr (ht ▸ hk)
        obtain ⟨hg, hne⟩ := Finset.mem_sdiff.mp hx
        have hs := Finset.ssubset_insert hne
        have hf := fewer hs (Finset.insert_subset hg hw.1)
        have hu := ih (hp.trans hs.1) hsol (covered hc hs.1) (by omega)
        simpa only [ne_eq, Query.run_map, ht, prepend, Option.map_eq_none_iff] using hu

/-- At least the trial beginning with the solution's first move succeeds.
An earlier successful trial is just as useful. -/
theorem segment_complete (rules : HighRules r J G) (hp : J ⊆ P)
    (sol : Reach r 4 P G) (hne : P ≠ G) (hc : G \ P ⊆ axes.toFinset) :
    (segment axes G P).run r ≠ none := by
  obtain ⟨a, ha, hsol⟩ := scan_solution sol hne hc
  obtain ⟨_, hx, ht, _⟩ := mem_scan.mp ha
  obtain ⟨hg, hn⟩ := Finset.mem_sdiff.mp hx
  have hs := Finset.ssubset_insert hn
  have hf := fewer hs (Finset.insert_subset hg sol.choose_spec.1)
  have hlen := (Finset.card_le_card hc).trans (List.toFinset_card_le _)
  have hu := throughFour_complete (n := axes.length - 1) rules
    (hp.trans hs.1) hsol (covered hc hs.1) (by omega)
  rw [segment, Query.run_bind]
  intro he
  have hfail := Query.tryList_none he _ ha
  rw [trial, Query.run_map, ht, prepend, Option.map_eq_none_iff] at hfail
  exact hu hfail

/-- Commit each nonempty successful segment. No continuation or history
of failed trials is used as an input to the next phase. -/
theorem phases_complete (rules : HighRules r J G) (hp : J ⊆ P)
    (sol : Reach r 4 P G) (hc : G \ P ⊆ axes.toFinset) (hn : (G \ P).card ≤ n) :
    (phases axes G n P).run r ≠ none := by
  induction n generalizing P with
  | zero =>
    rw [phases, Query.run, ite_eq_left (no_more sol.choose_spec.1 hn)]
    simp
  | succ n ih =>
    rw [phases]
    split
    · simp [Query.run]
    · rename_i hne
      rw [Query.run_bind]
      cases he : (segment axes G P).run r with
      | none => exact (segment_complete rules hp sol hne hc he).elim
      | some s =>
        obtain ⟨⟨hu, hg, hstop⟩, hs⟩ := segment_sound sol.choose_spec.1 (walk_start sol.choose_spec) he
        have hsol : Reach r 4 s.2 G := by
          rcases hstop with hy | hr
          · exact ⟨[], hy ▸ walk_nil (walk_finish hu)⟩
          · exact high_merge rules sol hp hu.1 hg hr
        have hf := fewer hs hg
        have hv := ih (hp.trans hs.1) hsol (covered hc hs.1) (by omega)
        simpa only [ne_eq, Query.run_map, Option.map_eq_none_iff] using hv

theorem search_complete (rules : HighRules r J G) (hc : G \ J ⊆ axes.toFinset)
    (sol : Reach r 4 J G) : (search axes G J).run r ≠ none := by
  have hw := sol.choose_spec
  rw [search, ite_eq_left hw.1, Query.run, ite_eq_left ((min_le_left _ _).trans (walk_start hw))]
  exact phases_complete rules (Finset.Subset.refl _) sol hc
    ((Finset.card_le_card hc).trans (List.toFinset_card_le _))

end TTOrder.High
