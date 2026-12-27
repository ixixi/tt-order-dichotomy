module

public import TTOrder.Cost.FlatAlgebra.Powers

/-! Inspect concatenated lists over the input field. All three tests
remain exact for the associated block spaces over a larger field. -/

@[expose] public section
namespace TTOrder.FlatAlgebra

open Module Submodule
open Prepare (Mat space central Inspect)
variable {I K F : Type} [Field K] [Field F] {j : ℕ}

noncomputable def contains (x y : List (Mat K j)) := decide (dimension (x ++ y) ≤ dimension x)

theorem contains_iff (x y : List (Mat K j)) : contains x y = true ↔ space y ≤ space x := by
  classical
  rw [← Prepare.contains_iff,contains,Prepare.contains,dimension_eq,dimension_eq,
    Prepare.dimension_eq,Prepare.dimension_eq]

theorem contains_map (φ : K →+* F) (x y : List (Mat K j)) :
    contains x y = true ↔ space (y.map φ.mapMatrix) ≤ space (x.map φ.mapMatrix) := by
  rw [← contains_iff,contains,contains,← List.map_append,dimension_map,dimension_map]

theorem central_map [DecidableEq K] (φ : K →+* F) (x : List (Mat K j)) :
    central x = true ↔
      ∀ a ∈ space (x.map φ.mapMatrix), ∀ b ∈ space (x.map φ.mapMatrix), Commute a b := by
  classical
  have hinj : Function.Injective (φ.mapMatrix : Mat K j → Mat F j) := by
    intro a b he; ext i l; exact φ.injective (congrFun (congrFun he i) l)
  rw [← Prepare.central_iff]
  simp only [central,List.all_eq_true,decide_eq_true_eq]
  constructor
  · intro h a ha b hb
    obtain ⟨a,ha',rfl⟩ := List.mem_map.mp ha
    obtain ⟨b,hb',rfl⟩ := List.mem_map.mp hb
    rw [← map_mul,← map_mul,h _ ha' _ hb']
  · intro h a ha b hb
    apply hinj
    rw [map_mul,map_mul]
    exact h _ (List.mem_map.mpr ⟨a,ha,rfl⟩) _ (List.mem_map.mpr ⟨b,hb,rfl⟩)

variable [DecidableEq I] {V : I → Submodule F (Mat F j)} {x : I → List (Mat K j)} {G H : Finset I} {l : List I}

/-- The list may contain repeats. Each occurrence contributes the same
generators and the identity is included even for the empty family. -/
theorem blocks (φ : K →+* F) (hl : l.toFinset = G)
    (hx : ∀ i ∈ G, space ((x i).map φ.mapMatrix) = V i) :
    space ((basis (l.flatMap x)).map φ.mapMatrix) = (blockAlgebra V G).toSubmodule := by
  rw [basis_map]
  congr 1
  apply le_antisymm
  · apply Algebra.adjoin_le
    intro a ha
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp ha
    obtain ⟨i,hi,hu⟩ := List.mem_flatMap.mp hu
    have hg : i ∈ G := hl ▸ List.mem_toFinset.mpr hi
    apply le_blockAlgebra V hg
    rw [← hx i hg]
    exact subset_span (List.mem_map.mpr ⟨u,hu,rfl⟩)
  apply blockAlgebra_le
  intro i hi
  rw [← hx i hi,space,span_le]
  intro a ha
  apply Algebra.subset_adjoin
  obtain ⟨u,hu,rfl⟩ := List.mem_map.mp ha
  exact List.mem_map.mpr ⟨u,List.mem_flatMap.mpr ⟨i,List.mem_toFinset.mp (hl.symm ▸ hi),hu⟩,rfl⟩

theorem blocks_dimension (φ : K →+* F) (hl : l.toFinset = G)
    (hx : ∀ i ∈ G, space ((x i).map φ.mapMatrix) = V i) :
    dimension (basis (l.flatMap x)) = finrank F (blockAlgebra V G) := by
  rw [← dimension_map _ φ,dimension_eq,blocks φ hl hx]
  rfl

theorem blocks_contains (φ : K →+* F) (hl : l.toFinset = G)
    (hx : ∀ i ∈ G, space ((x i).map φ.mapMatrix) = V i) (y : List (Mat K j)) :
    contains (basis (l.flatMap x)) y = true ↔
      space (y.map φ.mapMatrix) ≤ (blockAlgebra V G).toSubmodule := by
  rw [contains_map φ,blocks φ hl hx]

variable [DecidableEq K]

noncomputable def inspect (x : I → List (Mat K j)) (l : List I) : Inspect I :=
  ⟨fun i => central (x i),fun G => dimension (basis (Prepare.generators x l G)),
    fun G i => contains (basis (Prepare.generators x l G)) (x i)⟩

theorem inspect_exact (φ : K →+* F) (hl : l.toFinset = H)
    (hx : ∀ i ∈ H, space ((x i).map φ.mapMatrix) = V i) :
    (inspect x l).Exact V H := by
  have hf (G : Finset I) (hg : G ⊆ H) :
      (l.filter fun i => i ∈ G).toFinset = G := by
    ext i
    simp only [List.mem_toFinset,List.mem_filter,decide_eq_true_eq]
    exact ⟨And.right,fun hi => ⟨List.mem_toFinset.mp (hl.symm ▸ hg hi),hi⟩⟩
  constructor
  · intro i hi
    simp only [inspect,central_map φ,hx i hi]
  · intro G hg _
    exact blocks_dimension φ (hf G hg) (fun i hi => hx i (hg hi))
  · intro G hg _ i hi
    rw [← hx i hi]
    exact blocks_contains φ (hf G hg) (fun i hi => hx i (hg hi)) (x i)

end TTOrder.FlatAlgebra
