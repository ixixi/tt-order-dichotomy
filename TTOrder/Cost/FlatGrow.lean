module

public import TTOrder.Cost.FlatGrow.Witness

/-! Maximal unforced components in the implication graph, one copy
of each regardless of the number of possible representatives. -/

@[expose] public section
namespace TTOrder.FlatGrow
open Queue FlatBook

variable {I K : Type} [DecidableEq I] [Fintype I] [Field K] {n : I → ℕ}
  {T : Tensor K n} {r : Ask} {v : View I}

omit [Fintype I] in
theorem all_key (v : View I) (S : Finset I) (P : ℕ → Bool) :
    (v.key S).all P = true ↔ ∀ i ∈ S, P (v.name i) = true := by
  rw [List.all_eq_true]
  constructor
  · exact fun h i hi => h _ ((v.mem S i).mpr hi)
  · intro h j hj
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hj
    exact h i ((v.mem _ _).mp hj)

theorem reaches_key (h : Accurate v T r) (L R : Finset I) (i j : I) :
    reaches (ground v) r (v.key L) (v.key R) (v.name i) (v.name j) = true ↔
      Requires (Product.test T) L R i j := by
  rw [reaches,decide_eq_true_eq,paths,walk_mem v (h.edge_key L R)]

theorem forced_key (h : Accurate v T r) (L R : Finset I) (i : I) :
    forced (ground v) r (v.key L) (v.key R) (v.name i) = true ↔
      Forced (Product.test T) L R i := by
  rw [forced,any_ground]
  simp only [Bool.and_eq_true,h.seed_key,reaches_key h,Forced]

theorem keep_key (h : Accurate v T r) (L R S : Finset I) (i : I) :
    keep (ground v) r (v.key L) (v.key R) (v.key S) (v.name i) = true ↔
      MaximalBlock (Product.test T) L R S i := by
  simp only [keep,Bool.and_eq_true,decide_eq_true_eq,v.mem,all_key,Bool.or_eq_true,
    Bool.not_eq_true',← Bool.not_eq_true,forced_key h,reaches_key h,MaximalBlock,and_assoc,
    imp_iff_not_or]

theorem part_key (h : Accurate v T r) (L R : Finset I) (i : I) :
    part (ground v) r (v.key L) (v.key R) (v.name i) =
      v.key (Product.part (Product.test T) L R i) := by
  apply key_filter
  intro j
  simp only [Bool.and_eq_true,reaches_key h,Product.mem_part,Block]

theorem family_key (h : Accurate v T r) (L R S : Finset I) :
    Lists (family (ground v) r (v.key L) (v.key R) (v.key S)) v (Product.family T L R S) := by
  refine ⟨List.nodup_dedup _,?_⟩
  ext x
  rw [List.mem_toFinset,family,List.mem_dedup,List.mem_map,Finset.mem_image]
  constructor
  · rintro ⟨a,ha,rfl⟩
    obtain ⟨ha,hk⟩ := List.mem_filter.mp ha
    obtain ⟨i,rfl⟩ := ground_preimage v ha
    exact ⟨_,Product.mem_blocks.mpr ⟨i,(keep_key h L R S i).mp hk,rfl⟩,(part_key h L R i).symm⟩
  · rintro ⟨B,hb,rfl⟩
    obtain ⟨i,hi,rfl⟩ := Product.mem_blocks.mp hb
    exact ⟨_,List.mem_filter.mpr ⟨ground_mem v i,(keep_key h L R S i).mpr hi⟩,part_key h L R i⟩

end TTOrder.FlatGrow
