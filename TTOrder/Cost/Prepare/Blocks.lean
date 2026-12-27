module

public import TTOrder.Cost.Prepare.Reach
public import TTOrder.Cost.Program.Row
public import TTOrder.Cost.Recover.Select

/-! Populate the implication graph from one rank table. Unary gains
force vertices and binary gains give the directed edges. Materializing
the closure requires one traversal per vertex. -/

@[expose] public section
namespace TTOrder.Prepare
open Finset High

variable {I K : Type} [DecidableEq I] [Field K] {n : I → ℕ}
  {L R S : Finset I} {w : List I}

def requests (w : List I) (L R : Finset I) :=
  code L R :: ((w.map fun i => code L (insert i R)) ++
    (w ×ˢ w).map fun p => code (insert p.1 L) (insert p.2 R))

def graphCalls (d : ℕ) := d + d*d + 1

theorem request_count (w : List I) (L R : Finset I) :
    (requests w L R).length = graphCalls w.length := by
  simp [requests,graphCalls,List.length_product]

variable [Fintype I]

def edges (r : Answer I) (L R : Finset I) (i : I) : Finset I :=
  univ.filter fun j => decide (i ∉ L ∧ i ∉ R ∧ j ∉ L ∧ j ∉ R ∧ i ≠ j ∧
    r (code L R) < r (code (insert i L) (insert j R)))

def seeds (r : Answer I) (L R : Finset I) : Finset I :=
  univ.filter fun i => decide (i ∈ L ∨
    (i ∉ L ∧ i ∉ R ∧ r (code L R) < r (code L (insert i R))))

def classes (w : List I) (r : Answer I) (L R S : Finset I) : Finset (Finset I) :=
  let g := Recover.store w (fun _ => ∅) (edges r L R)
  let paths := Recover.store w (fun _ => ∅) (reach g)
  let forced := (seeds r L R).biUnion paths
  let keep := S.filter fun i => i ∉ forced ∧ ∀ j ∈ S, i ∈ paths j → j ∈ paths i
  keep.image fun i => univ.filter fun j => i ∈ paths j ∧ j ∈ paths i

def blocks (w : List I) (L R S : Finset I) : Ask I (Finset (Finset I)) :=
  (Program.gather (requests w L R)).map fun r => classes w r L R S

theorem blocks_tests (w : List I) (L R S : Finset I) (r : Answer I) :
    (blocks w L R S).tests r = graphCalls w.length := by
  rw [blocks,Query.tests_map,Program.gather_cost,request_count]

theorem answer_at (T : Tensor K n) {A B : Finset I} (h : code A B ∈ requests w L R) :
    (Program.gather (requests w L R)).run (oracle T) (code A B) = Product.test T A B := by
  rw [Program.gather_eq _ h,oracle,(side_code A B).1,(side_code A B).2]
  rfl

theorem edge_iff (T : Tensor K n) (hw : w.toFinset = univ) (L R : Finset I) (i j : I) :
    let r := (Program.gather (requests w L R)).run (oracle T)
    j ∈ edges r L R i ↔ Arrow (Product.test T) L R i j := by
  have h (i : I) : i ∈ w := List.mem_toFinset.mp (by rw [hw]; exact mem_univ _)
  have hm : code (insert i L) (insert j R) ∈ requests w L R :=
    List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_map.mpr
      ⟨(i,j),List.mem_product.mpr ⟨h i,h j⟩,rfl⟩))
  have he : code L R ∈ requests w L R := List.mem_cons_self
  simp only [edges,mem_filter,mem_univ,true_and,decide_eq_true_eq,
    answer_at T hm,answer_at T he,Arrow]

theorem seed_iff (T : Tensor K n) (hw : w.toFinset = univ) (L R : Finset I) (i : I) :
    let r := (Program.gather (requests w L R)).run (oracle T)
    i ∈ seeds r L R ↔ MustLeft (Product.test T) L R i := by
  have h : i ∈ w := List.mem_toFinset.mp (by rw [hw]; exact mem_univ _)
  have hm : code L (insert i R) ∈ requests w L R :=
    List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_map.mpr ⟨i,h,rfl⟩))
  have he : code L R ∈ requests w L R := List.mem_cons_self
  simp only [seeds,mem_filter,mem_univ,true_and,decide_eq_true_eq,
    answer_at T hm,answer_at T he,MustLeft]

theorem blocks_run (T : Tensor K n) (hw : w.toFinset = univ) (L R S : Finset I) :
    (blocks w L R S).run (oracle T) = Product.family T L R S := by
  have h (i : I) : i ∈ w := List.mem_toFinset.mp (by rw [hw]; exact mem_univ _)
  let r := (Program.gather (requests w L R)).run (oracle T)
  let g := Recover.store w (fun _ => ∅) (edges r L R)
  let paths := Recover.store w (fun _ => ∅) (reach g)
  have hg : (fun a b => b ∈ g a) = Arrow (Product.test T) L R := by
    funext a b
    unfold g
    rw [Recover.store_mem _ _ _ a (h a)]
    exact propext (edge_iff T hw L R a b)
  have hp (a b : I) : b ∈ paths a ↔ Requires (Product.test T) L R a b := by
    unfold paths
    rw [Recover.store_mem _ _ _ a (h a),reach_iff,hg]
  have hf (i : I) : i ∈ (seeds r L R).biUnion paths ↔ Forced (Product.test T) L R i := by
    simp only [mem_biUnion,hp,Forced]
    exact exists_congr fun j => and_congr (seed_iff T hw L R j) Iff.rfl
  have hc (i : I) : (univ.filter fun j => i ∈ paths j ∧ j ∈ paths i) =
      Product.part (Product.test T) L R i := by
    ext j
    simp only [mem_filter,mem_univ,true_and,hp,Product.mem_part,Block]
  rw [blocks,Query.run_map]
  change classes w r L R S = _
  ext B
  rw [classes,mem_image,Product.mem_blocks]
  apply exists_congr
  intro i
  rw [mem_filter,hc,hf]
  unfold paths g at hp
  simp only [hp,MaximalBlock]

end TTOrder.Prepare
