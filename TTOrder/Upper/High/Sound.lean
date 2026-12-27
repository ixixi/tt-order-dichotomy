module

public import TTOrder.Upper.High.Algorithm

/-! Every successful segment is a walk to the goal or a rank-three cut.
The soundness of the returned word needs no rank lower bound. -/

@[expose] public section
namespace TTOrder.High

variable {I : Type} [DecidableEq I] {r : Finset I → ℕ}
  {P Y G : Finset I} {axes w : List I} {s : Segment I} {x : I} {n : ℕ}

theorem walk_nil (hr : r P ≤ 4) : Walk r 4 P P [] := by
  simp [Walk, cutAt, hr]

theorem walk_start (h : Walk r 4 P Y w) : r P ≤ 4 := by
  simpa [cutAt] using h.2.2.2 0 (Nat.zero_le _)

theorem walk_finish (h : Walk r 4 P Y w) : r Y ≤ 4 := by
  simpa only [h.last] using h.2.2.2 w.length le_rfl

theorem walk_cons (hr : r P ≤ 4) (hx : x ∉ P) (h : Walk r 4 (insert x P) Y w) :
    Walk r 4 P Y (x :: w) := by
  have hs : Walk r 4 P (insert x P) [x] := by
    refine ⟨Finset.subset_insert .., by simp, ?_, ?_⟩
    · ext a
      by_cases he : a = x
      · simp [he, hx]
      · simp [he]
    · intro t _
      cases t with
      | zero => simpa [cutAt] using hr
      | succ t => simpa [cutAt] using walk_start h
  exact walk_append hs h

/-- A trial may end before G only if its final cut has rank three. -/
def Finished (r : Finset I → ℕ) (G P : Finset I) (s : Segment I) : Prop :=
  Walk r 4 P s.2 s.1 ∧ s.2 ⊆ G ∧ (s.2 = G ∨ r s.2 = 3)

private theorem finish_now (hg : P ⊆ G) (hr : r P ≤ 4) (he : P = G ∨ r P = 3) :
    Finished r G P ([], P) := ⟨walk_nil hr, hg, he⟩

private theorem finish_prepend (hr : r P ≤ 4) (hx : x ∉ P) {u : Option (Segment I)}
    (h : ∀ t, u = some t → Finished r G (insert x P) t) (he : prepend x u = some s) :
    Finished r G P s ∧ P ⊂ s.2 := by
  obtain ⟨t, ht, rfl⟩ := Option.map_eq_some_iff.mp he
  obtain ⟨hw, hy⟩ := h t ht
  exact ⟨⟨walk_cons hr hx hw, hy⟩, Finset.ssubset_iff.mpr ⟨x, hx, hw.1⟩⟩

theorem throughFour_sound (hg : P ⊆ G) (hr : r P ≤ 4)
    (hs : (throughFour axes G n P (r P)).run r = some s) :
    Finished r G P s := by
  induction n generalizing P s with
  | zero =>
    rw [throughFour, Query.run] at hs
    split at hs
    · cases hs
      exact finish_now hg hr (by assumption)
    · contradiction
  | succ n ih =>
    rw [throughFour] at hs
    split at hs
    · rw [Query.run] at hs
      cases hs
      exact finish_now hg hr (by assumption)
    · rw [Query.run_bind] at hs
      cases he : (scan G P axes).run r with
      | nil => rw [he] at hs; contradiction
      | cons a ys =>
        have ha : a ∈ (scan G P axes).run r := by rw [he]; exact List.mem_cons_self
        obtain ⟨_, hx, ht, hk⟩ := mem_scan.mp ha
        obtain ⟨hxg, hxp⟩ := Finset.mem_sdiff.mp hx
        rw [he] at hs
        simp only [Query.run_map, ht] at hs
        exact (finish_prepend hr hxp
          (fun _ => ih (Finset.insert_subset hxg hg) (ht ▸ hk)) hs).1

theorem segment_sound (hg : P ⊆ G) (hr : r P ≤ 4)
    (hs : (segment axes G P).run r = some s) : Finished r G P s ∧ P ⊂ s.2 := by
  rw [segment, Query.run_bind] at hs
  obtain ⟨a, ha, he⟩ := Query.tryList_some hs
  obtain ⟨_, hx, ht, hk⟩ := mem_scan.mp ha
  obtain ⟨hxg, hxp⟩ := Finset.mem_sdiff.mp hx
  rw [trial, Query.run_map, ht] at he
  exact finish_prepend hr hxp
    (fun _ => throughFour_sound (Finset.insert_subset hxg hg) (ht ▸ hk)) he

theorem phases_sound (hg : P ⊆ G) (hr : r P ≤ 4)
    (hs : (phases axes G n P).run r = some w) : Walk r 4 P G w := by
  induction n generalizing P w with
  | zero =>
    rw [phases, Query.run] at hs
    split at hs
    · cases hs
      subst G
      exact walk_nil hr
    · contradiction
  | succ n ih =>
    rw [phases] at hs
    split at hs
    · rw [Query.run] at hs
      cases hs
      subst G
      exact walk_nil hr
    · rw [Query.run_bind] at hs
      cases he : (segment axes G P).run r with
      | none => rw [he] at hs; contradiction
      | some s =>
        obtain ⟨⟨hu, hy, _⟩, _⟩ := segment_sound hg hr he
        rw [he] at hs
        simp only [Query.run_map] at hs
        obtain ⟨v, hv, rfl⟩ := Option.map_eq_some_iff.mp hs
        exact walk_append hu (ih hy (walk_finish hu) hv)

theorem search_sound (hs : (search axes G P).run r = some w) : Walk r 4 P G w := by
  rw [search] at hs
  split at hs
  · rename_i hg
    rw [Query.run] at hs
    split at hs
    · exact phases_sound hg (by omega) hs
    · contradiction
  · contradiction

end TTOrder.High
