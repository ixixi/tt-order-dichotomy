module

public import TTOrder.Upper.Search.Node

/-! A table entry checks all candidate lists as walks. In particular a
spurious response to a test of an inapplicable type cannot be accepted. -/

@[expose] public section
namespace TTOrder.Search

open Finset
variable {I : Type} [DecidableEq I] {r : Finset I → ℕ} {J S : Finset I}

abbrev Table (I : Type) := Finset I → Option (List I)

def Correct (r : Finset I → ℕ) (J S : Finset I) (answer : Option (List I)) : Prop :=
  (∀ w, answer = some w → Walk r 4 J S w) ∧ (answer = none ↔ ¬ Reach r 4 J S)

def candidates (a : Node I) (f : Table I) :=
  insert ([] : List I) (a.children.biUnion fun Y => (f Y).elim ∅ a.lift)

theorem candidate_mem {a : Node I} {f : Table I} {Y : Finset I} {w u : List I}
    (hy : Y ∈ a.children) (hf : f Y = some w) (hu : u ∈ a.lift w) : u ∈ candidates a f := by
  refine mem_insert_of_mem (mem_biUnion.mpr ⟨Y,hy,?_⟩)
  simpa only [hf, Option.elim_some] using hu

theorem candidate_complete [Fintype I] {a : Node I} (ha : Valid r J S a)
    {f : Table I} (hf : ∀ Y ∈ a.children, Correct r J Y (f Y)) (h : Reach r 4 J S) :
    ∃ u ∈ candidates a f, Walk r 4 J S u := by
  by_cases he : S = J
  · subst S
    obtain ⟨w,hw⟩ := h
    exact ⟨[],mem_insert_self ..,High.walk_nil (High.walk_start hw)⟩
  obtain ⟨Y,hy,hr⟩ := ha.descend he h
  cases e : f Y with
  | none => exact ((hf Y hy).2.mp e hr).elim
  | some w =>
    obtain ⟨u,hu,hw⟩ := ha.ascend Y hy w ((hf Y hy).1 w e)
    exact ⟨u,candidate_mem hy e hu,hw⟩

noncomputable def lookup (r : Finset I → ℕ) (J S : Finset I) (a : Node I) (f : Table I) :
    Option (List I) := by
  classical
  let ok := (candidates a f).filter (Walk r 4 J S)
  exact if h : ok.Nonempty then some h.choose else none

theorem lookup_correct [Fintype I] {a : Node I} (ha : Valid r J S a)
    {f : Table I} (hf : ∀ Y ∈ a.children, Correct r J Y (f Y)) :
    Correct r J S (lookup r J S a f) := by
  classical
  unfold lookup
  dsimp only
  split
  · rename_i h
    have hw := (mem_filter.mp h.choose_spec).2
    exact ⟨fun w e => Option.some.inj e ▸ hw,
      ⟨fun h => by contradiction, fun h => (h ⟨_,hw⟩).elim⟩⟩
  · rename_i h
    exact ⟨fun w e => by contradiction, ⟨fun _ hr => by
      obtain ⟨u,hu,hw⟩ := candidate_complete ha hf hr
      exact h ⟨u,mem_filter.mpr ⟨hu,hw⟩⟩,fun _ => rfl⟩⟩

theorem candidates_bound [Fintype I] {a : Node I} (ha : Valid r J S a)
    {f : Table I} (hf : ∀ Y ∈ a.children, Correct r J Y (f Y)) :
    (candidates a f).card ≤ Fintype.card I * (72 * (Fintype.card I + 1)) + 1 ∧
    ∀ u ∈ candidates a f, u.length ≤ 3 * Fintype.card I := by
  constructor
  · apply (card_insert_le _ _).trans
    refine Nat.add_le_add_right (card_biUnion_le.trans ?_) _
    let d := Fintype.card I
    calc
      _ ≤ ∑ _Y ∈ a.children, 72 * (d + 1) := by
        apply sum_le_sum
        intro Y hy
        cases e : f Y with
        | none => simp
        | some w => exact (ha.liftSize Y hy w ((hf Y hy).1 w e)).1
      _ ≤ _ := by rw [sum_const,smul_eq_mul]; exact Nat.mul_le_mul_right _ ha.few
  · intro u hu
    rcases mem_insert.mp hu with rfl | h
    · simp
    obtain ⟨Y,hy,h⟩ := mem_biUnion.mp h
    cases e : f Y with
    | none => simp [e] at h
    | some w =>
      rw [e] at h
      exact (ha.liftSize Y hy w ((hf Y hy).1 w e)).2 _ h

end TTOrder.Search
