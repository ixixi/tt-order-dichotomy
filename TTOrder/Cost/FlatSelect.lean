module

public import TTOrder.Cost.FlatSelect.Inspect

/-! The selected blocks and the algebra basis have a joint certificate.
Block labels may live on any injective global numbering of the axes. -/

@[expose] public section
namespace TTOrder.FlatSelect

open Prepare (Mat space)
open FlatAlgebra (basis dimension inspect)
open Queue (Word Batch View Lists)
open Module

variable {I K F : Type} [DecidableEq I] [Field K] [Field F] [DecidableEq K] {j : ℕ}

theorem basis_spec (x : I → List (Mat K j)) (l : List I) :
    let z := run x l
    LinearIndependent K z.2.1.get ∧ z.2.1.length = z.2.2 ∧ z.2.2 ≤ j*j ∧
      ∃ A : Subalgebra K (Mat K j), space z.2.1 = A.toSubmodule ∧ z.2.2 = finrank K A := by
  let y := (l.filter fun i => decide (i ∈ best x l)).flatMap x
  have he : dimension (basis y) = finrank K (Algebra.adjoin K {a | a ∈ y}) := by
    rw [FlatAlgebra.dimension_eq,FlatAlgebra.basis_eq]
    rfl
  exact ⟨FlatAlgebra.basis_independent y,(FlatAlgebra.basis_length y).trans he.symm,
    FlatAlgebra.dimension_le (basis y),_,FlatAlgebra.basis_eq y,he⟩

theorem uniform_list (φ : K →+* F) {V : I → Submodule F (Mat F j)}
    {x : I → List (Mat K j)} {H : Finset I} {l : List I}
    (hl : l.toFinset = H) (hn : l.Nodup)
    (hx : ∀ i ∈ H, space ((x i).map φ.mapMatrix) = V i)
    (hk : j ≤ 4) (hm : 177 ≤ H.card) (hu : ∀ i ∈ H, 1 ∈ V i)
    (hd : ∀ i ∈ H, 2 ≤ finrank F (V i))
    (hc : ∀ i ∈ H, ∀ e ∈ H, i ≠ e → ∀ a ∈ V i, ∀ b ∈ V e, Commute a b) :
    let z := run x l
    ∃ A : Subalgebra F (Mat F j), z.1.Nodup ∧ UniformFamily V H z.1.toFinset A ∧
      space (z.2.1.map φ.mapMatrix) = A.toSubmodule ∧ LinearIndependent F (z.2.1.map φ.mapMatrix).get ∧
      z.2.2 = finrank F A := by
  let G := ((inspect x l).extract l).1
  have he := FlatAlgebra.inspect_exact φ hl hx
  obtain ⟨hg,_,hz,hr,hf⟩ := he.uniform hl hn hk hm hu hd hc
  have ht : (l.filter fun i => i ∈ G).toFinset = G := by
    ext i
    simp only [List.mem_toFinset,List.mem_filter,decide_eq_true_eq]
    exact ⟨And.right,fun hi => ⟨List.mem_toFinset.mp (hl.symm ▸ hg hi),hi⟩⟩
  rw [run_eq]
  exact ⟨_,hz,hf,FlatAlgebra.blocks φ ht (fun i hi => hx i (hg hi)),FlatAlgebra.independent_map _ φ,hr⟩

theorem unkey (v : View I) {H : Finset (Finset I)} {l : Batch} (hl : Lists l v H) :
    ∃ m : List (Finset I), m.map v.key = l ∧ m.toFinset = H ∧ m.Nodup := by
  let m := l.map (Function.invFun v.key)
  have he : m.map v.key = l := by
    rw [show m = _ from rfl,List.map_map]
    apply List.map_congr_left (g := id) _ |>.trans (List.map_id _)
    intro a ha
    obtain ⟨i,_,rfl⟩ := (hl.mem _).mp ha
    exact congrArg v.key (Function.leftInverse_invFun v.inj i)
  have hm := hl.1
  rw [← he] at hm
  refine ⟨m,he,Finset.image_injective v.inj ?_,List.Nodup.of_map _ hm⟩
  rw [← List.toFinset_map,he,hl.2]

theorem uniform (φ : K →+* F) (v : View I)
    {V : Finset I → Submodule F (Mat F j)} {x : Word → List (Mat K j)}
    {H : Finset (Finset I)} {l : Batch} (hl : Lists l v H)
    (hx : ∀ B ∈ H, space ((x (v.key B)).map φ.mapMatrix) = V B)
    (hk : j ≤ 4) (hm : 177 ≤ H.card) (hu : ∀ i ∈ H, 1 ∈ V i)
    (hd : ∀ i ∈ H, 2 ≤ finrank F (V i))
    (hc : ∀ i ∈ H, ∀ e ∈ H, i ≠ e → ∀ a ∈ V i, ∀ b ∈ V e, Commute a b) :
    let z := run x l
    ∃ J A, Lists z.1 v J ∧ UniformFamily V H J A ∧
      space (z.2.1.map φ.mapMatrix) = A.toSubmodule ∧ LinearIndependent F (z.2.1.map φ.mapMatrix).get ∧
      z.2.2 = finrank F A := by
  obtain ⟨m,rfl,he,hn⟩ := unkey v hl
  obtain ⟨A,hz,hf,ha,hi,ht⟩ := uniform_list φ (x := x ∘ v.key) he hn hx hk hm hu hd hc
  rw [run_map m v.key v.inj]
  exact ⟨_,A,⟨hz.map v.inj,List.toFinset_map _ _⟩,hf,ha,hi,ht⟩

end TTOrder.FlatSelect
