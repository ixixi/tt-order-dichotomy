module

public import TTOrder.Cost.Prepare.Powers

/-! Construct the measurement interface using only finite lists of
matrices supplied for the blocks. No enumeration of a field or of
subalgebras is required. -/

@[expose] public section
namespace TTOrder.Prepare
open Module Submodule Finset

variable {I K : Type} [DecidableEq I] [Field K] [DecidableEq K] {j : ℕ}
  {V : I → Submodule K (Mat K j)} {l : List I} {F G : Finset I}

def generators (x : I → List (Mat K j)) (l : List I) (G : Finset I) :=
  (l.filter fun i => i ∈ G).flatMap x

def reps (x : I → List (Mat K j)) (l : List I) (G : Finset I) :=
  generate (generators x l G)

def inspect (x : I → List (Mat K j)) (l : List I) : Inspect I :=
  ⟨fun i => central (x i),fun G => dimension (reps x l G),
    fun G i => contains (reps x l G) (x i)⟩

variable {x : I → List (Mat K j)}

omit [Field K] [DecidableEq K] in
theorem generator_size (h : ∀ i ∈ l, (x i).length ≤ j*j) (hn : l.Nodup) (hg : G.card ≤ 4) :
    (generators x l G).length ≤ 4*(j*j) := by
  let u := l.filter fun i => i ∈ G
  have hu : u.toFinset ⊆ G := by
    intro i hi
    exact of_decide_eq_true (List.mem_filter.mp (List.mem_toFinset.mp hi)).2
  have hs : u.length ≤ 4 := by
    rw [← List.toFinset_card_of_nodup (show u.Nodup from hn.filter _)]
    exact (card_le_card hu).trans hg
  have he := List.sum_le_length_nsmul (u.map fun i => (x i).length) (j*j) (by
    intro r hr
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hr
    exact h i (List.mem_filter.mp hi).1)
  rw [List.length_map,smul_eq_mul] at he
  rw [generators,List.length_flatMap]
  exact he.trans (Nat.mul_le_mul_right _ hs)

theorem reps_eq (hl : l.toFinset = F) (hx : ∀ i ∈ F, space (x i) = V i) (hg : G ⊆ F) :
    space (reps x l G) = (blockAlgebra V G).toSubmodule := by
  rw [reps,generate_eq]
  congr 1
  apply le_antisymm
  · apply Algebra.adjoin_le
    intro a ha
    obtain ⟨i,hi,ha⟩ := List.mem_flatMap.mp ha
    have hG := of_decide_eq_true (List.mem_filter.mp hi).2
    apply le_blockAlgebra V hG
    rw [← hx i (hg hG)]
    exact subset_span ha
  apply blockAlgebra_le
  intro i hi
  rw [← hx i (hg hi),space,span_le]
  intro a ha
  apply Algebra.subset_adjoin
  refine List.mem_flatMap.mpr ⟨i,List.mem_filter.mpr ⟨?_,decide_eq_true hi⟩,ha⟩
  exact List.mem_toFinset.mp (hl.symm ▸ hg hi)

theorem inspect_exact (hl : l.toFinset = F) (hx : ∀ i ∈ F, space (x i) = V i) :
    (inspect x l).Exact V F := by
  constructor
  · intro i hi
    simp only [inspect,central_iff,hx i hi]
  · intro G hg _
    exact (dimension_eq _).trans (congrArg (fun S : Submodule K (Mat K j) => finrank K S)
      (reps_eq hl hx hg))
  · intro G hg _ i hi
    simp only [inspect,contains_iff,reps_eq hl hx hg,hx i hi]

end TTOrder.Prepare
