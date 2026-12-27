module

public import TTOrder.Upper.HighTensor
public import TTOrder.Upper.Components.Paths
public import TTOrder.Upper.Search.Lookup

/-! Lower thresholds use the same interval inequalities. Adding a
constant to the tested rank preserves the comparisons within a level.
No change of physical dimensions is needed. -/

@[expose] public section
namespace TTOrder.Low
open Finset

variable {I K : Type} [Fintype I] [DecidableEq I] [Field K]
  {n : I → ℕ} {T : Tensor K n} {b : ℕ} {J G C : Finset I} {i j : I} {w : List I}

def shift (b : ℕ) (r : Finset I → ℕ) (S : Finset I) := r S + (4 - b)

theorem rules (hb : 1 ≤ b) (h4 : b ≤ 4) (h : b-1 ≤ partialRank T J Gᶜ) :
    HighRules (shift b (cutRank T)) J G := by
  constructor
  · intro X hj hg
    have hx := h.trans (partialRank_sound T hj (disjoint_compl_right.mono_left hg))
    unfold shift
    omega
  rintro X Y ⟨hj,hx⟩ ⟨hj',hy⟩ hp hq
  have he : b-1 ≤ partialRank T (X ∩ Y) (X ∪ Y)ᶜ :=
    h.trans (partialRank_mono T (disjoint_compl_right.mono_left (show X ∩ Y ⊆ X ∪ Y from inter_subset_left.trans subset_union_left)) (subset_inter hj hj')
      (compl_le_compl (union_subset hx hy)))
  obtain ⟨h₁,h₂⟩ := crossing_at_rank he
  unfold shift at *
  constructor
  · intro e
    obtain ⟨hu,hi⟩ := h₁ (by omega)
    refine ⟨by omega,fun h' => ?_⟩
    have hh := hi (by omega)
    omega
  · intro hi
    have hh := h₂ (by omega) (by omega) (by omega)
    omega

omit [Fintype I] [Field K] in
theorem walk {r : Finset I → ℕ} (hb : b ≤ 4) :
    Walk (shift b r) 4 J G w ↔ Walk r b J G w := by
  have eq (S) : shift b r S ≤ 4 ↔ r S ≤ b := by unfold shift; omega
  simp only [Walk,eq]

omit [Fintype I] [Field K] in
theorem reach {r : Finset I → ℕ} (hb : b ≤ 4) :
    Reach (shift b r) 4 J G ↔ Reach r b J G := exists_congr fun _ => walk hb

theorem whole_two (ht : T ≠ 0) : HighRules (shift 2 (cutRank T)) ∅ univ := by
  apply rules (by decide) (by decide)
  rw [compl_univ,partialRank_empty ht]

theorem endpoints (h2 : 2 ≤ b) (h3 : b ≤ 3) (hij : i ≠ j) (he : SameComponent T i j) (hi : i ∈ C) :
    HighRules (shift b (cutRank T)) {i} (C.erase j) := by
  apply rules (by omega) (by omega)
  have hj : ({j} : Finset I) ⊆ (C.erase j)ᶜ := by simp
  have h := he.resolve_left hij

  have hh : ({i} : Finset I) ⊆ C.erase j := by simp [hi,hij]
  exact (show b-1 ≤ 2 by omega).trans (h.trans
      (partialRank_mono T (disjoint_compl_right.mono_left hh) (Subset.refl _) hj))

end TTOrder.Low
