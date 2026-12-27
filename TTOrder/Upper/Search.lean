module

public import TTOrder.Upper.Search.Table
public import TTOrder.Upper.Restricted
public import TTOrder.Upper.Transfer

/-! A schedule for each component suffices. Tabulation returns an
order on the original axes or certifies impossibility. The bounds
here count table entries, not the cost of constructing a schedule. -/

@[expose] public section
namespace TTOrder

open Finset Search

variable {I K : Type} [Fintype I] [DecidableEq I] [Field K]
  {n : I → ℕ} {T : Tensor K n} {J G H B : Finset I}

def tableBound (d e : ℕ) := 1 + d * (1 + (d+1)^e * d)

def BoundedTable (T : Tensor K n) (J G : Finset I) (e : ℕ)
    (a : Finset I → Node I) : Prop :=
  Schedule (cutRank T) J G a ∧
    (forks a G).card ≤ (Fintype.card I + 1)^e

theorem BoundedTable.entries {e : ℕ} {a : Finset I → Node I} (h : BoundedTable T J G e a) :
    (∑ t ∈ range (G.card+1), (layer a G t).card) ≤ tableBound (Fintype.card I) e := by
  rw [h.1.visits]
  exact h.1.nodes.trans (Nat.add_le_add_left
    (Nat.mul_le_mul (card_le_univ _) (Nat.add_le_add_left (Nat.mul_le_mul_right _ h.2) _)) _)

theorem solve_interval [Infinite K] (ht : T ≠ 0) (single : ∀ i j, SameComponent T i j)
    (hj : J ⊆ G) {m : ℕ} (hm : 4 ≤ partialRank T J Gᶜ + m) :
    ∃ a, BoundedTable T J G (m + m + 176) a ∧
      Correct (cutRank T) J G (run (cutRank T) J G a) := by
  obtain ⟨a,ha,hb⟩ := tensor_schedule ht single hj hm
  exact ⟨a,⟨ha,hb⟩,ha.result⟩

theorem solve_interior [Infinite K] (ht : T ≠ 0) (single : ∀ i j, SameComponent T i j)
    (g : RankBoundary T 2 B J H) :
    ∃ a, BoundedTable T J Hᶜ 180 a ∧
      Correct (cutRank T) J Hᶜ (run (cutRank T) J Hᶜ a) := by
  apply solve_interval (m := 2) ht single
  · exact fun _ hi => mem_compl.mpr (disjoint_left.mp g.disjoint hi)
  · rw [compl_compl]
    have := linked_two single g.left g.right g.disjoint
    omega

theorem solve_root [Infinite K] (ht : T ≠ 0) (single : ∀ i j, SameComponent T i j) :
    ∃ a, BoundedTable T ∅ univ 182 a ∧
      Correct (cutRank T) ∅ univ (run (cutRank T) ∅ univ a) := by
  apply solve_interval (m := 3) ht single (empty_subset _)
  simp [partialRank_empty ht]

/-- A successful return must include an actual order. -/
def OrderAnswer (T : Tensor K n) (b : ℕ) (o : Option (List I)) : Prop :=
  (∀ w, o = some w → Fits T b w) ∧ (o = none ↔ ¬HasOrder T b)

abbrev Forest (I : Type) := (C : Finset I) → Finset ↥C → Node ↥C

noncomputable def output (T : Tensor K n) (x : Coord n) (a : Forest I) (C : Finset I) :=
  run (cutRank (factorOn T x C)) ∅ univ (a C)

noncomputable def assemble (T : Tensor K n) (x : Coord n) (a : Forest I) : Option (List I) := by
  classical
  exact if ∀ C ∈ components T, output T x a C ≠ none then
    some ((components T).toList.flatMap fun C =>
      ((output T x a C).getD []).map Subtype.val)
    else none

theorem assemble_correct [Infinite K] {x : Coord n} (hx : T x ≠ 0) (a : Forest I)
    (ha : ∀ C ∈ components T, BoundedTable (factorOn T x C) ∅ univ 182 (a C)) :
    OrderAnswer T 4 (assemble T x a) := by
  classical
  have ho (C) (hc : C ∈ components T) : OrderAnswer (factorOn T x C) 4 (output T x a C) := by
    have h := (ha C hc).1.result
    exact ⟨fun w hw => (walk_univ_iff _ (by decide)).mp (h.1 w hw),
      h.2.trans (not_congr (reach_univ_iff _ (by decide)))⟩
  unfold assemble
  split
  · rename_i h
    have hw (C) (hc : C ∈ components T) :
        Fits (factorOn T x C) 4 ((output T x a C).getD []) := by
      cases he : output T x a C with
      | none => exact (h C hc he).elim
      | some w => exact (ho C hc).1 w he
    have hf := factorOn_concat hx (by decide : 1 ≤ 4)
      (fun C => (output T x a C).getD []) hw _ (nodup_toList _) (toList_toFinset _)
    exact ⟨fun _ he => (Option.some.inj he) ▸ hf,iff_of_false (by simp) fun hn => hn ⟨_,hf⟩⟩
  · rename_i h
    refine ⟨fun w hw => (by cases hw),iff_of_true rfl ?_⟩
    intro ht
    apply h
    intro C hc he
    exact (ho C hc).2.mp he ((hasOrder_iff_factorOn hx (by decide)).mp ht C hc)

theorem solve_four [Infinite K] {x : Coord n} (hx : T x ≠ 0) :
    ∃ a : Forest I, (∀ C ∈ components T, BoundedTable (factorOn T x C) ∅ univ 182 (a C)) ∧
      OrderAnswer T 4 (assemble T x a) := by
  classical
  have hc (C : Finset I) : ∃ a, C ∈ components T →
      BoundedTable (factorOn T x C) ∅ univ 182 a := by
    by_cases h : C ∈ components T
    · obtain ⟨a,ha,_⟩ := solve_root (factorOn_ne_zero hx C) (factorOn_single hx h)
      exact ⟨a,fun _ => ha⟩
    exact ⟨fun _ => stop _,fun hm => (h hm).elim⟩
  choose a ha using hc
  exact ⟨a,ha,assemble_correct hx a ha⟩

end TTOrder
