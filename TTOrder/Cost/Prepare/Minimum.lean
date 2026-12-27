module

public import TTOrder.Cost.Prepare.Blocks

/-! Compute the least rank-two side subject to two exterior anchors
and a prescribed set of axes. The full ground set is the failure
value, as it always contains the excluded anchor. -/

@[expose] public section
namespace TTOrder.Prepare
open Finset High

variable {I K : Type} [DecidableEq I] [Fintype I] [Field K] {n : I → ℕ}
  {T : Tensor K n} {w : List I} {i j : I} {B S : Finset I}

def closure (w : List I) (i j : I) (B : Finset I) (r : Answer I) :=
  let g := Recover.store w (fun _ => ∅) (edges r {i} {j})
  let paths := Recover.store w (fun _ => ∅) (reach g)
  (seeds r {i} {j} ∪ B).biUnion paths

def raw (w : List I) (i j : I) (B : Finset I) :=
  (Program.gather (requests w {i} {j})).map (closure w i j B)

def least (w : List I) (i j : I) (B : Finset I) : Ask I (Finset I) :=
  (raw w i j B).bind fun U =>
    (ask U Uᶜ).map fun t =>
      if i ∈ U ∧ j ∉ U ∧ B ⊆ U ∧ t ≤ 2 then U else univ

def Admits (T : Tensor K n) (i j : I) (B S : Finset I) :=
  i ∈ S ∧ j ∉ S ∧ B ⊆ S ∧ cutRank T S ≤ 2

theorem least_cost (r : Answer I) :
    (least w i j B).tests r = graphCalls w.length + 1 := by
  rw [least,Query.tests_bind,raw,Query.tests_map,Program.gather_cost,request_count,
    Query.tests_map,ask_tests]

theorem least_cases (T : Tensor K n) (w : List I) (i j : I) (B : Finset I) :
    let X := (least w i j B).run (oracle T)
    X = univ ∨ Admits T i j B X := by
  rw [least,Query.run_bind,Query.run_map,cut_run]
  split
  next h => exact .inr ⟨h.1,h.2.1,h.2.2.1,by have := h.2.2.2; omega⟩
  exact .inl rfl

theorem raw_mem (hw : w.toFinset = univ) (T : Tensor K n) (i j a : I) (B : Finset I) :
    a ∈ (raw w i j B).run (oracle T) ↔
      ∃ b, (MustLeft (Product.test T) {i} {j} b ∨ b ∈ B) ∧
        Requires (Product.test T) {i} {j} b a := by
  let r := (Program.gather (requests w {i} {j})).run (oracle T)
  let g := Recover.store w (fun _ => ∅) (edges r {i} {j})
  let paths := Recover.store w (fun _ => ∅) (reach g)
  have h (a : I) : a ∈ w := List.mem_toFinset.mp (by rw [hw]; exact mem_univ _)
  have hg : (fun a b => b ∈ g a) = Arrow (Product.test T) {i} {j} := by
    funext a b
    unfold g
    rw [Recover.store_mem _ _ _ a (h a)]
    exact propext (edge_iff T hw _ _ _ _)
  have hp (a b : I) : b ∈ paths a ↔ Requires (Product.test T) {i} {j} a b := by
    unfold paths
    rw [Recover.store_mem _ _ _ a (h a),reach_iff,hg]
  rw [raw,Query.run_map]
  change a ∈ (seeds r {i} {j} ∪ B).biUnion paths ↔ _
  simp only [mem_biUnion,mem_union,hp]
  exact exists_congr fun b => and_congr (or_congr_left (seed_iff T hw _ _ b)) Iff.rfl

variable [Infinite K]

theorem least_spec (hw : w.toFinset = univ) (hl : LinkedAt T 2)
    (h : Admits T i j B S) :
    let X := (least w i j B).run (oracle T)
    Admits T i j B X ∧ X ⊆ S := by
  obtain ⟨hi,hj,hB,hr⟩ := h
  have hd : Disjoint S {j} := disjoint_singleton_right.mpr hj
  have hp : partialRank T {i} {j} = cutRank T S :=
    le_antisymm (partialRank_sound T (singleton_subset_iff.mpr hi) hd)
      (hr.trans (hl (singleton_nonempty _) (singleton_nonempty _)
        (hd.mono_left (singleton_subset_iff.mpr hi))))
  have hwit : Product.Witness T {i} {j} S :=
    ⟨singleton_subset_iff.mpr hi,hd,hp.symm,hr.trans (by decide)⟩
  let X := (raw w i j B).run (oracle T)
  have hx : X ⊆ S := by
    intro a ha
    obtain ⟨b,hb,ht⟩ := (raw_mem hw T i j a B).mp ha
    exact hwit.follows.requires_mem (hb.elim (hwit.follows.left _) (fun h => hB h)) ht
  have hf : Follows (Product.test T) {i} {j} X := by
    refine ⟨fun a he => (raw_mem hw T i j a B).mpr ⟨a,.inl he,.refl⟩,
      fun a he hu => hwit.follows.right a he (hx hu),?_⟩
    intro a c hac ha
    obtain ⟨b,hb,ht⟩ := (raw_mem hw T i j a B).mp ha
    exact (raw_mem hw T i j c B).mpr ⟨b,hb,.tail ht hac⟩
  have hxB : B ⊆ X := fun a ha => (raw_mem hw T i j a B).mpr ⟨a,.inr ha,.refl⟩
  obtain ⟨hl',hr',he⟩ := (hwit.follows_iff_rank X).mp hf
  have he' : Admits T i j B X :=
    ⟨singleton_subset_iff.mp hl',disjoint_singleton_right.mp hr',hxB,he.trans_le hr⟩
  rw [least,Query.run_bind,Query.run_map,cut_run,
    ite_eq_left ⟨he'.1,he'.2.1,hxB,(min_le_left _ _).trans he'.2.2.2⟩]
  exact ⟨he',hx⟩

end TTOrder.Prepare
