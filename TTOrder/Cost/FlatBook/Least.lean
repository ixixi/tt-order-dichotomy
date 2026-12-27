module

public import TTOrder.Cost.FlatBook.Keys

/-! Singleton anchors, implication graphs and the least admissible cut. -/

@[expose] public section
namespace TTOrder.FlatBook
open Queue Finset

variable {I K : Type} [DecidableEq I] (v : View I)

theorem step_key {f : ℕ → ℕ → Bool} {G : I → Finset I}
    (hf : ∀ i j, f (v.name i) (v.name j) = true ↔ j ∈ G i) (U : Finset I) :
    step (ground v) f (v.key U) = v.key (Prepare.advance G U) := by
  apply key_filter
  intro j
  simp only [Bool.or_eq_true,decide_eq_true_eq,v.mem,any_key,hf,Prepare.advance,
    mem_union,mem_biUnion]

variable [Fintype I]

theorem walk_key {f : ℕ → ℕ → Bool} {G : I → Finset I}
    (hf : ∀ i j, f (v.name i) (v.name j) = true ↔ j ∈ G i) (a : I) :
    walk (ground v) f (v.name a) = v.key (Prepare.reach G a) := by
  have aux (l : Word) : l.foldl (fun U _ => step (ground v) f U) [v.name a] =
      v.key (Prepare.visit G a l.length).1 := by
    induction l using List.reverseRec with
    | nil => exact (singleton v a).symm
    | append_singleton l b ih =>
      rw [List.foldl_append,ih,List.foldl_cons,List.foldl_nil,step_key v hf]
      simp [Prepare.visit]
  rw [walk,aux,ground_length,Prepare.reach]

theorem walk_mem {f : ℕ → ℕ → Bool} {R : I → I → Prop}
    (hf : ∀ i j, f (v.name i) (v.name j) = true ↔ R i j) (a b : I) :
    v.name b ∈ walk (ground v) f (v.name a) ↔ Relation.ReflTransGen R a b := by
  classical
  let G := fun i => univ.filter (R i)
  have he : (fun i j => j ∈ G i) = R := by funext i j; simp [G]
  have hh (i j : I) : f (v.name i) (v.name j) = true ↔ j ∈ G i := by simp [G,hf]
  rw [walk_key v hh,v.mem,Prepare.reach_iff,he]

variable [Field K] {n : I → ℕ} {v} {T : Tensor K n} {r : Ask} (h : Accurate v T r)

include h

theorem Accurate.edge_key (L R : Finset I) (i j : I) :
    edge (ground v) r (v.key L) (v.key R) (v.name i) (v.name j) = true ↔
      Arrow (Product.test T) L R i j := by
  simp [edge,free,add_key,h.test_key,v.name.injective.eq_iff,v.mem,Arrow,and_assoc]

theorem Accurate.seed_key (L R : Finset I) (i : I) :
    seed (ground v) r (v.key L) (v.key R) (v.name i) = true ↔
      MustLeft (Product.test T) L R i := by
  simp [seed,free,add_key,h.test_key,v.mem,MustLeft,and_assoc]

theorem Accurate.raw_key (i j : I) (B : Finset I) :
    raw (ground v) r (v.name i) (v.name j) (v.key B) =
      v.key ((Prepare.raw v.order i j B).run (Prepare.oracle T)) := by
  apply key_filter
  intro b
  rw [any_ground,Prepare.raw_mem (cover v),← singleton v i,← singleton v j]
  simp only [Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,v.mem,h.seed_key,
    walk_mem v (h.edge_key {i} {j}),Requires]

theorem Accurate.least_key (i j : I) (B : Finset I) :
    least (ground v) r (v.name i) (v.name j) (v.key B) =
      v.key ((Prepare.least v.order i j B).run (Prepare.oracle T)) := by
  simp only [least,h.raw_key,Prepare.least,High.Query.run_bind,High.Query.run_map,
    Prepare.cut_run,h.cut_key,Bool.and_eq_true,decide_eq_true_eq,v.mem,
    Bool.not_eq_true',decide_eq_false_iff_not,contained_key,and_assoc,apply_ite v.key,ground_key]

theorem Accurate.cell_key (i j u : I) :
    least (ground v) r (v.name i) (v.name j) [v.name u] =
      v.key ((Prepare.survey v.order).run (Prepare.oracle T) (i,j,u)) := by
  rw [← singleton v u,h.least_key,Prepare.survey_eq (cover v)]

end TTOrder.FlatBook
