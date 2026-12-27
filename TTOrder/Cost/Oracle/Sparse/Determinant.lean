module

public import TTOrder.Cost.Oracle.Grid

/-! If a sum of j-by-j matrices has nonzero determinant, some subsum of
at most j summands does too. Grouping by the image of each choice of
rows accounts for cancellations, including those in small characteristic. -/

@[expose] public section
namespace TTOrder.Oracle

open Matrix

variable {K X : Type} [CommRing K] [Fintype X] [DecidableEq X] {j : ℕ}

namespace Sparse

def used (f : Fin j → X) := Finset.univ.image f

omit [Fintype X] in
theorem used_subset (f : Fin j → X) (U : Finset X) :
    used f ⊆ U ↔ ∀ i, f i ∈ U := by
  simp [used, Finset.image_subset_iff]

def contribution (M : X → Matrix (Fin j) (Fin j) K) (U : Finset X) :=
  ∑ f : Fin j → X with used f = U, detRowAlternating (fun i => M (f i) i)

theorem group_det (M : X → Matrix (Fin j) (Fin j) K) (Y : Finset X) :
    (∑ x ∈ Y, M x).det = ∑ U ∈ Y.powerset, contribution M U := by
  let A : Finset (Fin j → X) := Fintype.piFinset fun _ => Y
  let g (f : Fin j → X) := detRowAlternating (fun i => M (f i) i)
  have he : (∑ x ∈ Y, M x).det = ∑ f ∈ A, g f := by
    have e : (∑ x ∈ Y, M x) = Matrix.of (fun i => ∑ x ∈ Y, M x i) := by
      ext i l
      simp only [of_apply,Matrix.sum_apply,Finset.sum_apply]
    rw [e]
    exact detRowAlternating.toMultilinearMap.map_sum_finset
      (fun i x => M x i) (fun _ => Y)
  have hm : ∀ f ∈ A, used f ∈ Y.powerset := fun f hf =>
    Finset.mem_powerset.mpr ((used_subset f Y).mpr (Fintype.mem_piFinset.mp hf))
  rw [he, ← Finset.sum_fiberwise_of_maps_to hm g]
  refine Finset.sum_congr rfl fun U hU => ?_
  have hsub := Finset.mem_powerset.mp hU
  have hf : A.filter (fun f => used f = U) =
      Finset.univ.filter (fun f : Fin j → X => used f = U) := by
    ext f
    simp only [Finset.mem_filter,Finset.mem_univ,true_and]
    refine ⟨And.right, fun he => ⟨?_,he⟩⟩
    exact Fintype.mem_piFinset.mpr ((used_subset f Y).mp (by rwa [he]))
  rw [hf]
  rfl

theorem small_support {M : X → Matrix (Fin j) (Fin j) K} {U : Finset X}
    (hu : contribution M U ≠ 0) : U.card ≤ j := by
  obtain ⟨f,hf,_⟩ := Finset.exists_ne_zero_of_sum_ne_zero hu
  rw [← (Finset.mem_filter.mp hf).2]
  exact Finset.card_image_le.trans (by simp)

end Sparse

open Sparse in
/-- The retained terms keep their original values. The statement also
covers a zero-size determinant and rings with zero divisors. -/
theorem sparse_det (M : X → Matrix (Fin j) (Fin j) K)
    (hne : (∑ x, M x).det ≠ 0) :
    ∃ U : Finset X, U.card ≤ j ∧ (∑ x ∈ U, M x).det ≠ 0 := by
  classical
  rw [group_det] at hne
  let good := Finset.univ.powerset.filter (fun U => contribution M U ≠ 0)
  have hgood : good.Nonempty := by
    obtain ⟨U,hU,h⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
    exact ⟨U,Finset.mem_filter.mpr ⟨hU,h⟩⟩
  obtain ⟨U,hU,hmin⟩ := Finset.exists_min_image good Finset.card hgood
  have hu := (Finset.mem_filter.mp hU).2
  refine ⟨U,small_support hu,?_⟩
  rw [group_det, Finset.sum_eq_single_of_mem U (Finset.mem_powerset.mpr (Finset.Subset.refl _))]
  · exact hu
  · intro V hV hne
    by_contra hn
    have hle := hmin V (Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr (Finset.subset_univ _),hn⟩)
    exact hne (Finset.eq_of_subset_of_card_le (Finset.mem_powerset.mp hV) hle)

end TTOrder.Oracle
