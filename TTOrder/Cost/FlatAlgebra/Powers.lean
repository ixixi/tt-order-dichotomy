module

public import TTOrder.Cost.FlatAlgebra.Basic

/-! Start at the identity and close the span under left multiplication.
Each round uses a basis of the previous span. The resulting ordered
basis is unchanged by scalar extension except for entrywise mapping. -/

@[expose] public section
namespace TTOrder.FlatAlgebra

open Submodule Module
open Prepare (Mat space products)
variable {K F : Type} [Field K] [Field F] {j : ℕ} (x : List (Mat K j))

noncomputable def powers : ℕ → List (Mat K j)
  | 0 => [1]
  | t+1 => prune (products x (powers t))

noncomputable def basis := powers x (j*j+1)

theorem dimension_get : dimension x = Set.finrank K (Set.range x.get) := by
  have he : Set.range x.get = {a | a ∈ x} := by
    ext a; exact List.mem_iff_get.symm
  rw [dimension_eq,he]
  rfl

theorem prune_length : (prune x).length = dimension x := by
  refine le_antisymm (prune_spec x).1 ?_
  have h := finrank_range_le_card (R := K) (prune x).get
  rw [← dimension_get,Fintype.card_fin,dimension_eq,(prune_spec x).2] at h
  rwa [dimension_eq]

theorem prune_independent : LinearIndependent K (prune x).get := by
  rw [linearIndependent_iff_card_eq_finrank_span,Fintype.card_fin,← dimension_get,
    prune_length,dimension_eq,dimension_eq,(prune_spec x).2]

theorem basis_independent : LinearIndependent K (basis x).get := by
  rw [basis,powers]
  exact prune_independent _

theorem basis_size : (basis x).length ≤ j*j := by
  rw [basis,powers,prune_length]
  exact dimension_le _

theorem products_le {y z : List (Mat K j)} (h : space y ≤ space z) :
    space (products x y) ≤ space (products x z) := by
  have hz : space z ≤ space (products x z) :=
    span_mono (fun _ h => List.mem_append_left _ h)
  apply span_le.mpr
  intro a ha
  rcases List.mem_append.mp ha with ha|ha
  · exact hz (h (subset_span ha))
  obtain ⟨⟨b,c⟩,hm,rfl⟩ := List.mem_map.mp ha
  obtain ⟨hb,hc⟩ := List.mem_product.mp hm
  have he := h (subset_span hc)
  change b*c ∈ space (products x z)
  clear * - he hb
  induction he using Submodule.span_induction with
  | mem c hc =>
    exact subset_span (List.mem_append_right _
      (List.mem_map.mpr ⟨(b,c),List.mem_product.mpr ⟨hb,hc⟩,rfl⟩))
  | zero => simp
  | add a b _ _ ha hb => rw [mul_add]; exact add_mem ha hb
  | smul r c _ h => rw [mul_smul_comm]; exact smul_mem _ _ h

theorem powers_eq [DecidableEq K] (t : ℕ) :
    space (powers x t) = space (Prepare.powers x t) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [powers,Prepare.powers,(prune_spec _).2,(Prepare.prune_spec _).2]
    exact le_antisymm (products_le _ ih.le) (products_le _ ih.ge)

theorem basis_eq : space (basis x) = (Algebra.adjoin K {a | a ∈ x}).toSubmodule := by
  classical
  rw [basis,powers_eq]
  exact Prepare.generate_eq x

theorem basis_length : (basis x).length = finrank K (Algebra.adjoin K {a | a ∈ x}) := by
  have h := (linearIndependent_iff_card_eq_finrank_span.mp (basis_independent x))
  rw [Fintype.card_fin,← dimension_get,dimension_eq,basis_eq] at h
  exact h

variable (φ : K →+* F)

theorem products_map (y : List (Mat K j)) :
    products (x.map φ.mapMatrix) (y.map φ.mapMatrix) = (products x y).map φ.mapMatrix := by
  have hp {A : Type} (a b : List A) :
      a ×ˢ b = a.flatMap (fun u => b.map (fun v => (u,v))) := rfl
  simp [products,hp,List.flatMap_map,List.map_flatMap,List.map_map,Function.comp_def]

theorem powers_map (t : ℕ) :
    powers (x.map φ.mapMatrix) t = (powers x t).map φ.mapMatrix := by
  induction t with
  | zero => simp [powers]
  | succ t ih => rw [powers,powers,ih,products_map,prune_map]

theorem basis_natural : basis (x.map φ.mapMatrix) = (basis x).map φ.mapMatrix :=
  powers_map _ _ _

theorem basis_map : space ((basis x).map φ.mapMatrix) =
    (Algebra.adjoin F {a | a ∈ x.map φ.mapMatrix}).toSubmodule := by
  rw [← basis_natural,basis_eq]

theorem independent_map : LinearIndependent F ((basis x).map φ.mapMatrix).get := by
  rw [← basis_natural]
  exact basis_independent _

end TTOrder.FlatAlgebra
