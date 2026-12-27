module

public import TTOrder.Cost.Prepare.Candidates

/-! Select a minimum-dimensional algebra by finite comparisons. We
retain all internally commuting blocks. Distinct blocks already
commute with each other. -/

@[expose] public section
namespace TTOrder.Prepare
open Finset Module

structure Inspect (I : Type) where
  central : I → Bool
  dim : Finset I → ℕ
  contains : Finset I → I → Bool

namespace Inspect
variable {I K R : Type} [DecidableEq I] [Field K] [Ring R] [Algebra K R]
  {V : I → Submodule K R} {F : Finset I} {l : List I} (d : Inspect I)

def pool (l : List I) := l.filter d.central

def enough (l : List I) (G : Finset I) :=
  decide (familySize (d.dim G) ≤ (l.filter (d.contains G)).length)

def options (l : List I) := (slots l 4).filter (d.enough l)

def best (l : List I) := ((d.options l).argmin d.dim).getD ∅

def selected (l : List I) (G : Finset I) :=
  (l.filter (d.contains G)).take (familySize (d.dim G))

def extract (l : List I) :=
  let H := d.pool l
  let G := d.best H
  (G,d.selected H G)

theorem options_length (l : List I) :
    (d.options l).length ≤ (l.length+1)^4 :=
  (List.length_filter_le _ _).trans_eq (slots_length _ _)

structure Exact (V : I → Submodule K R) (F : Finset I) : Prop where
  central : ∀ i ∈ F, d.central i = true ↔ ∀ a ∈ V i, ∀ b ∈ V i, Commute a b
  dim : ∀ G ⊆ F, G.card ≤ 4 → d.dim G = finrank K (blockAlgebra V G)
  contains : ∀ G ⊆ F, G.card ≤ 4 → ∀ i ∈ F,
    d.contains G i = true ↔ V i ≤ (blockAlgebra V G).toSubmodule

variable {d} {G : Finset I}

theorem Exact.selected (hd : d.Exact V F) (hl : l.toFinset ⊆ F) (hn : l.Nodup)
    (h : G ∈ d.options l) :
    (d.selected l G).toFinset ⊆ l.toFinset ∧
    (d.selected l G).toFinset.card = familySize (finrank K (blockAlgebra V G)) ∧
    ∀ i ∈ (d.selected l G).toFinset, V i ≤ (blockAlgebra V G).toSubmodule := by
  obtain ⟨hg,hc⟩ := (mem_slots _ _ _).mp (List.mem_filter.mp h).1
  have hs := (List.mem_filter.mp h).2
  rw [enough,decide_eq_true_eq] at hs
  unfold Inspect.selected
  refine ⟨?_,?_,?_⟩
  · intro i hi
    exact List.mem_toFinset.mpr (List.mem_filter.mp
      (List.mem_of_mem_take (List.mem_toFinset.mp hi))).1
  · rw [List.toFinset_card_of_nodup ((hn.filter _).take),List.length_take,min_eq_left hs,
      hd.dim G (hg.trans hl) hc]
  · intro i hi
    obtain ⟨hi,ht⟩ := List.mem_filter.mp (List.mem_of_mem_take (List.mem_toFinset.mp hi))
    exact (hd.contains G (hg.trans hl) hc i (hl (List.mem_toFinset.mpr hi))).mp ht

theorem Exact.option (hd : d.Exact V F) (hl : l.toFinset ⊆ F) (hn : l.Nodup) :
    G ∈ d.options l ↔ G ⊆ l.toFinset ∧ G.card ≤ 4 ∧
      EnoughBlocks V l.toFinset (blockAlgebra V G) := by
  rw [options,List.mem_filter,mem_slots,enough,decide_eq_true_eq]
  constructor
  · rintro ⟨⟨hg,hc⟩,hs⟩
    have h : G ∈ d.options l := List.mem_filter.mpr
      ⟨(mem_slots _ _ _).mpr ⟨hg,hc⟩,decide_eq_true hs⟩
    exact ⟨hg,hc,_,hd.selected hl hn h⟩
  · rintro ⟨hg,hc,J,hJ,hcard,hle⟩
    refine ⟨⟨hg,hc⟩,?_⟩
    rw [hd.dim G (hg.trans hl) hc,← hcard,← List.toFinset_card_of_nodup (hn.filter _)]
    apply card_le_card
    intro i hi
    exact List.mem_toFinset.mpr (List.mem_filter.mpr ⟨List.mem_toFinset.mp (hJ hi),
      (hd.contains G (hg.trans hl) hc i (hl (hJ hi))).mpr (hle i hi)⟩)

variable [FiniteDimensional K R] [Nontrivial R]

theorem Exact.best_mem (hd : d.Exact V F) (hl : l.toFinset ⊆ F) (hn : l.Nodup)
    (hm : 162 ≤ l.toFinset.card) (hc : finrank K (blockAlgebra V l.toFinset) ≤ 5) :
    d.best l ∈ d.options l ∧
    ∀ B : Subalgebra K R, finrank K B ≤ 5 → EnoughBlocks V l.toFinset B →
      finrank K (blockAlgebra V (d.best l)) ≤ finrank K B := by
  have hs : EnoughBlocks V l.toFinset (blockAlgebra V l.toFinset) := by
    have h : familySize (finrank K (blockAlgebra V l.toFinset)) ≤ l.toFinset.card := by
      unfold familySize
      split_ifs <;> omega
    obtain ⟨J,hj,he⟩ := exists_subset_card_eq h
    exact ⟨J,hj,he,fun _ hi => le_blockAlgebra V (hj hi)⟩
  obtain ⟨G,hg,_,he⟩ := candidate_below V hs hc
  have ho : G ∈ d.options l := (hd.option hl hn).mpr
    ⟨(mem_generatorCandidates.mp hg).1,(mem_generatorCandidates.mp hg).2,he⟩
  have he' : d.best l ∈ (d.options l).argmin d.dim := by
    unfold best
    cases hu : (d.options l).argmin d.dim with
    | none => exact (List.not_mem_nil (List.argmin_eq_none.mp hu ▸ ho)).elim
    | some x => rfl
  have hx := List.argmin_mem he'
  obtain ⟨h₁,h₂,_⟩ := (hd.option hl hn).mp hx
  refine ⟨hx,?_⟩
  intro B hb hB
  obtain ⟨H,hH,hHB,hE⟩ := candidate_below V hB hb
  obtain ⟨h₃,h₄⟩ := mem_generatorCandidates.mp hH
  have hle := List.le_of_mem_argmin ((hd.option hl hn).mpr ⟨h₃,h₄,hE⟩) he'
  rw [hd.dim _ (h₁.trans hl) h₂,hd.dim _ (h₃.trans hl) h₄] at hle
  exact hle.trans (Submodule.finrank_mono (Subalgebra.toSubmodule.monotone hHB))

end Inspect
end TTOrder.Prepare
