module

public import TTOrder.Upper.Components.Clique

/-! The equivalence classes of the two-axis relation form a partition.
Every class has rank one against its complement for a nonzero tensor. -/

@[expose] public section
namespace TTOrder

variable {I K : Type} [Fintype I] [DecidableEq I] [Field K] {n : I → ℕ}
  {T : Tensor K n} {C D L R : Finset I} {i j : I}

/-- A class is recovered by testing the axes against any one of its members. -/
noncomputable def component (T : Tensor K n) (i : I) : Finset I := by
  classical
  exact Finset.univ.filter (SameComponent T i)

noncomputable def components (T : Tensor K n) : Finset (Finset I) :=
  Finset.univ.image (component T)

theorem mem_component : j ∈ component T i ↔ SameComponent T i j := by
  classical
  simp [component]

theorem mem_components : C ∈ components T ↔ ∃ i, component T i = C := by
  simp [components]

theorem component_mem (T : Tensor K n) (i : I) : component T i ∈ components T :=
  mem_components.mpr ⟨i,rfl⟩

theorem component_nonempty (h : C ∈ components T) : C.Nonempty := by
  obtain ⟨i,rfl⟩ := mem_components.mp h
  exact ⟨i,mem_component.mpr (.inl rfl)⟩

theorem components_cover (T : Tensor K n) : (components T).biUnion id = Finset.univ := by
  refine Finset.eq_univ_of_forall fun i => Finset.mem_biUnion.mpr ?_
  exact ⟨_,component_mem T i,mem_component.mpr (.inl rfl)⟩

variable [Infinite K]

theorem component_of_mem (h : C ∈ components T) (hi : i ∈ C) : component T i = C := by
  obtain ⟨k,rfl⟩ := mem_components.mp h
  have he := mem_component.mp hi
  ext j
  rw [mem_component,mem_component]
  exact ⟨he.trans,he.symm.trans⟩

theorem components_disjoint (hc : C ∈ components T) (hd : D ∈ components T)
    (hne : C ≠ D) : Disjoint C D :=
  Finset.disjoint_left.mpr fun _ hi hj =>
    hne ((component_of_mem hc hi).symm.trans (component_of_mem hd hj))

theorem component_disjoint_union (hc : C ∈ components T) {P : Finset (Finset I)}
    (hp : P ⊆ components T) (hn : C ∉ P) : Disjoint C (P.biUnion id) := by
  apply Finset.disjoint_left.mpr
  intro i hi hj
  obtain ⟨D,hd,hi'⟩ := Finset.mem_biUnion.mp hj
  exact Finset.disjoint_left.mp (components_disjoint hc (hp hd) (fun e => hn (e ▸ hd))) hi hi'

/-- Every nonempty pair of disjoint groups within a class has partial rank
at least two. -/
theorem component_partialRank (hc : C ∈ components T) (hl : L ⊆ C) (hr : R ⊆ C)
    (hd : Disjoint L R) (hL : L.Nonempty) (hR : R.Nonempty) : 2 ≤ partialRank T L R := by
  obtain ⟨i,hi⟩ := hL
  obtain ⟨j,hj⟩ := hR
  have he : SameComponent T i j :=
    mem_component.mp (by rw [component_of_mem hc (hl hi)]; exact hr hj)
  have hne : i ≠ j := fun e => Finset.disjoint_left.mp hd hi (e ▸ hj)
  exact (he.resolve_left hne).trans
    (partialRank_mono T hd (Finset.singleton_subset_iff.mpr hi) (Finset.singleton_subset_iff.mpr hj))

/-- The rank of a component cut follows from local detection at the empty
test. Neither a unary test nor a pair crossing a class boundary can gain. -/
theorem component_rank (hn : T ≠ 0) (hc : C ∈ components T) : cutRank T C = 1 := by
  have hp := partialRank_empty hn
  have le := partialRank_sound T (Finset.empty_subset C) (Finset.disjoint_empty_right _)
  rw [hp] at le
  refine le_antisymm (le_of_not_gt fun h => ?_) le
  rcases gain_local T (Finset.empty_subset C) (Finset.disjoint_empty_right _) (hp.trans_lt h) with
    ⟨i,_,_,hg⟩ | ⟨j,_,_,hg⟩ | ⟨i,hi,_,j,hj,_,hg⟩
  · rw [hp,partialRank_one_side hn] at hg
    exact (lt_irrefl _) hg
  · rw [hp,partialRank_swap,partialRank_one_side hn] at hg
    exact (lt_irrefl _) hg
  · rw [hp] at hg
    apply hj
    rw [← component_of_mem hc hi]
    exact mem_component.mpr (.inr hg)

end TTOrder
