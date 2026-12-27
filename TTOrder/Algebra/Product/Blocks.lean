module

public import TTOrder.Algebra.Product.Split

/-! Turn the selected maximal implication classes into a family of
pairwise disjoint axis sets. Removing the complementary classes realizes
every vertex of the cube. -/

@[expose] public section
namespace TTOrder.Product

variable {I : Type} [Fintype I] [DecidableEq I] {h : Test I}
  {L R S B E : Finset I} {i j : I}

noncomputable def part (h : Test I) (L R : Finset I) (j : I) : Finset I := by
  classical
  exact Finset.univ.filter fun i => Block h L R i j

noncomputable def blocks (h : Test I) (L R S : Finset I) : Finset (Finset I) := by
  classical
  exact (S.filter (MaximalBlock h L R S)).image (part h L R)

noncomputable def core (h : Test I) (L R S : Finset I) :=
  S \ (blocks h L R S).biUnion id

theorem mem_part : i ∈ part h L R j ↔ Block h L R i j := by
  classical
  simp [part]

theorem mem_blocks : B ∈ blocks h L R S ↔ ∃ j, MaximalBlock h L R S j ∧ part h L R j = B := by
  classical
  rw [blocks,Finset.mem_image]
  constructor
  · rintro ⟨j,hj,he⟩
    exact ⟨j,(Finset.mem_filter.mp hj).2,he⟩
  · rintro ⟨j,hj,he⟩
    exact ⟨j,Finset.mem_filter.mpr ⟨hj.1,hj⟩,he⟩

theorem block_nonempty (hb : B ∈ blocks h L R S) : B.Nonempty := by
  obtain ⟨j,_,rfl⟩ := mem_blocks.mp hb
  exact ⟨j,mem_part.mpr ⟨.refl,.refl⟩⟩

theorem block_requires (hb : B ∈ blocks h L R S) (hi : i ∈ B) (hj : j ∈ B) :
    Requires h L R i j := by
  obtain ⟨u,_,rfl⟩ := mem_blocks.mp hb
  exact (mem_part.mp hi).1.trans (mem_part.mp hj).2

theorem block_eq (hb : B ∈ blocks h L R S) (hi : i ∈ B) : B = part h L R i := by
  obtain ⟨u,_,rfl⟩ := mem_blocks.mp hb
  obtain ⟨h₁,h₂⟩ := mem_part.mp hi
  ext j
  rw [mem_part,mem_part]
  exact ⟨fun ⟨a,b⟩ => ⟨a.trans h₂,h₁.trans b⟩, fun ⟨a,b⟩ => ⟨a.trans h₁,h₂.trans b⟩⟩

theorem blocks_disjoint (hb : B ∈ blocks h L R S) (he : E ∈ blocks h L R S)
    (hne : B ≠ E) : Disjoint B E :=
  Finset.disjoint_left.mpr fun _ hi hj => hne ((block_eq hb hi).trans (block_eq he hj).symm)

theorem core_subset : core h L R S ⊆ S := Finset.sdiff_subset

theorem core_disjoint (hb : B ∈ blocks h L R S) : Disjoint (core h L R S) B :=
  Finset.disjoint_left.mpr fun _ hi hj =>
    (Finset.mem_sdiff.mp hi).2 (Finset.mem_biUnion.mpr ⟨B,hb,hj⟩)

theorem blocks_cover (h : Test I) (L R S : Finset I) (i : I)
    (hi : i ∉ core h L R S) (hj : i ∉ Sᶜ) : ∃ B ∈ blocks h L R S, i ∈ B := by
  have hs : i ∈ S := by simpa using hj
  exact Finset.mem_biUnion.mp (by_contra fun he => hi (Finset.mem_sdiff.mpr ⟨hs,he⟩))

theorem block_subset (hs : Follows h L R S) (hb : B ∈ blocks h L R S) : B ⊆ S := by
  obtain ⟨j,hj,rfl⟩ := mem_blocks.mp hb
  intro i hi
  exact hs.requires_mem hj.1 (mem_part.mp hi).2

/-- A cut following the implications cannot split an equivalence class. -/
theorem closed_block {Y : Finset I} (hy : Follows h L R Y) (hb : B ∈ blocks h L R S)
    (hi : (B ∩ Y).Nonempty) : B ⊆ Y := by
  obtain ⟨i,hi⟩ := hi
  obtain ⟨hb',hy'⟩ := Finset.mem_inter.mp hi
  exact fun _ hj => hy.requires_mem hy' (block_requires hb hb' hj)

omit [Fintype I] in
private theorem mem_erase {D : Set I} :
    i ∈ eraseBlocks h L R S D ↔ i ∈ S ∧ ¬ ∃ j ∈ D, Block h L R i j := by
  classical
  exact Finset.mem_filter

theorem cube_follows (hs : Follows h L R S) {F : Finset (Finset I)}
    (hf : F ⊆ blocks h L R S) : Follows h L R (core h L R S ∪ F.biUnion id) := by
  classical
  let drop := {j | MaximalBlock h L R S j ∧ part h L R j ∉ F}
  have he : eraseBlocks h L R S drop = core h L R S ∪ F.biUnion id := by
    ext i
    rw [mem_erase,Finset.mem_union]
    constructor
    · rintro ⟨hi,hn⟩
      by_cases hmem : i ∈ (blocks h L R S).biUnion id
      · obtain ⟨B,hb,hbi⟩ := Finset.mem_biUnion.mp hmem
        obtain ⟨j,hj,rfl⟩ := mem_blocks.mp hb
        have hF : part h L R j ∈ F := by
          by_contra hd
          exact hn ⟨j,⟨hj,hd⟩,mem_part.mp hbi⟩
        exact .inr (Finset.mem_biUnion.mpr ⟨_,hF,hbi⟩)
      · exact .inl (Finset.mem_sdiff.mpr ⟨hi,hmem⟩)
    · rintro (hi | hi)
      · refine ⟨core_subset hi,?_⟩
        rintro ⟨j,⟨hj,_⟩,hij⟩
        exact Finset.disjoint_left.mp (core_disjoint (mem_blocks.mpr ⟨j,hj,rfl⟩)) hi
          (mem_part.mpr hij)
      · obtain ⟨B,hb,hi⟩ := Finset.mem_biUnion.mp hi
        refine ⟨block_subset hs (hf hb) hi,?_⟩
        rintro ⟨j,⟨hj,hn⟩,hij⟩
        have hu : part h L R j ∈ blocks h L R S := mem_blocks.mpr ⟨j,hj,rfl⟩
        have e : B = part h L R j :=
          (block_eq (hf hb) hi).trans (block_eq hu (mem_part.mpr hij)).symm
        exact hn (e ▸ hb)
  rw [← he]
  exact hs.erase drop fun _ hj => hj.1

end TTOrder.Product
