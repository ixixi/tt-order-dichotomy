module

public import TTOrder.Cost.Prepare.Survey

/-! To find a boundary of B, try two anchors outside B. Remove B
from the least side containing the first anchor and B. For anchors
in opposite exterior groups, this gives another valid left group. -/

@[expose] public section
namespace TTOrder.Prepare
open Finset High Search

variable {I K : Type} [DecidableEq I] [Fintype I] [Field K] {n : I → ℕ}
  {T : Tensor K n} {w : List I} {B L R : Finset I}

def boundary (w : List I) (B : Finset I) (p : I × I) : Ask I (Option (Finset I)) :=
  (least w p.1 p.2 B).bind fun U =>
    let X := U \ B
    let Y := (X ∪ B)ᶜ
    (ask X Xᶜ).bind fun a => (ask Y Yᶜ).map fun b =>
      if X.Nonempty ∧ Y.Nonempty ∧ a ≤ 2 ∧ b ≤ 2 then some X else none

theorem boundary_cost (r : Answer I) (p : I × I) :
    (boundary w B p).tests r = graphCalls w.length + 1 + (1+1) := by
  simp only [boundary,Query.tests_bind,least_cost,Query.tests_map,ask_tests]

theorem boundary_some {p : I × I}
    (h : (boundary w B p).run (oracle T) = some L) :
    RankBoundary T 2 B L (L ∪ B)ᶜ := by
  simp only [boundary,Query.run_bind,Query.run_map,cut_run] at h
  split at h
  next hh =>
    obtain rfl := Option.some.inj h
    exact ⟨hh.1,hh.2.1,sdiff_disjoint,rfl,by have := hh.2.2.1; omega,
      by have := hh.2.2.2; omega⟩
  contradiction

variable [Infinite K]

theorem boundary_success (hw : w.toFinset = univ) (hl : LinkedAt T 2)
    (g : RankBoundary T 2 B L R) {i j : I} (hi : i ∈ L) (hj : j ∈ R) :
    (boundary w B (i,j)).run (oracle T) ≠ none := by
  have hj' := mem_compl.mp (show j ∈ (L ∪ B)ᶜ from g.rest ▸ hj)
  have hl' : cutRank T (L ∪ B) ≤ 2 := by
    rw [← cutRank_compl T,← g.rest]
    exact g.right_rank
  let U := (least w i j B).run (oracle T)
  have hx : Admits T i j B (L ∪ B) := ⟨mem_union_left _ hi,hj',subset_union_right,hl'⟩
  obtain ⟨⟨hiU,hjU,hBU,hU⟩,hsub⟩ := least_spec hw hl hx
  have he : U \ B = U ∩ L := by
    ext a
    rw [mem_sdiff,mem_inter]
    exact and_congr_right fun ha =>
      ⟨fun hn => (mem_union.mp (hsub ha)).resolve_right hn,fun ha => disjoint_left.mp g.apart ha⟩
  have hu : (U \ B) ∪ B = U := sdiff_union_of_subset hBU
  have h1 : (U \ B).Nonempty := ⟨i,mem_sdiff.mpr ⟨hiU,disjoint_left.mp g.apart hi⟩⟩
  have h2 : Uᶜ.Nonempty := ⟨j,mem_compl.mpr hjU⟩
  have h3 : cutRank T (U \ B) ≤ 2 := by
    rw [he]
    exact (hl.inter_le g.left g.left_rank ⟨j,mem_inter.mpr ⟨mem_compl.mpr
      (disjoint_right.mp g.disjoint hj),mem_compl.mpr hjU⟩⟩).trans hU
  have h4 : cutRank T Uᶜ ≤ 2 := (cutRank_compl T U).trans_le hU
  simp only [boundary,Query.run_bind,Query.run_map,cut_run]
  change (if (U \ B).Nonempty ∧ ((U \ B) ∪ B)ᶜ.Nonempty ∧
    min (cutRank T (U \ B)) 5 ≤ 2 ∧ min (cutRank T ((U \ B) ∪ B)ᶜ) 5 ≤ 2 then
      some (U \ B) else none) ≠ none
  rw [hu,ite_eq_left ⟨h1,h2,(min_le_left _ _).trans h3,(min_le_left _ _).trans h4⟩]
  exact Option.some_ne_none _

def check (w : List I) (c : Survey I) (B : Finset I) : Ask I (Option (Finset I)) :=
  (ask B Bᶜ).bind fun r =>
    if B.Nonempty ∧ Bᶜ.Nonempty ∧ r = 2 ∧ clean w c B then
      Query.tryList (boundary w B) (w ×ˢ w)
    else .done none

def checkCalls (d : ℕ) := 1 + d*d*(graphCalls d + 1 + (1+1))

omit [Infinite K] in
theorem check_cost (c : Survey I) (r : Answer I) (B : Finset I) :
    (check w c B).tests r ≤ checkCalls w.length := by
  rw [check,Query.tests_bind,ask_tests,checkCalls]
  apply Nat.add_le_add_left
  split
  · rw [← List.length_product]
    exact Query.tryList_tests (fun p => (boundary_cost r p).le)
  exact Nat.zero_le _

theorem check_some (hw : w.toFinset = univ) (hl : LinkedAt T 2)
    (h : (check w ((survey w).run (oracle T)) B).run (oracle T) = some L) :
    StrongSide T 2 B ∧ RankBoundary T 2 B L (L ∪ B)ᶜ := by
  rw [check,Query.run_bind,cut_run] at h
  split at h
  next hh =>
    obtain ⟨_,_,hx⟩ := Query.tryList_some h
    exact ⟨⟨hh.1,hh.2.1,by have := hh.2.2.1; omega,(detects hw hl).mp hh.2.2.2⟩,
      boundary_some hx⟩
  contradiction

theorem check_success (hw : w.toFinset = univ) (hl : LinkedAt T 2) (h : Usable T B) :
    (check w ((survey w).run (oracle T)) B).run (oracle T) ≠ none := by
  obtain ⟨hb,L,R,g⟩ := h
  rw [check,Query.run_bind,cut_run,ite_eq_left
    ⟨hb.1,hb.2.1,by rw [hb.2.2.1]; decide,(detects hw hl).mpr hb.2.2.2⟩]
  obtain ⟨i,hi⟩ := g.left
  obtain ⟨j,hj⟩ := g.right
  have ha (x : I) : x ∈ w := List.mem_toFinset.mp (by rw [hw]; exact mem_univ _)
  exact fun hn => boundary_success hw hl g hi hj
    (Query.tryList_none hn (i,j) (List.mem_product.mpr ⟨ha i,ha j⟩))

end TTOrder.Prepare
