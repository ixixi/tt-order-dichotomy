module

public import TTOrder.Cost.FlatGrow.Code

/-! Coupling the list algorithm to the abstract greedy query tree.
On failure the candidate pair is unchanged, hence extra rounds are harmless. -/

@[expose] public section
namespace TTOrder.FlatGrow
open Queue FlatBook

variable {I K : Type} [DecidableEq I] (v : View I)

def encode (p : Prepare.Pair I) : Pair := (v.key p.1,v.key p.2)

theorem picks_key (S L : Finset I) :
    picks (ground v) (v.key S) (v.key L) =
      (L :: (v.order.filter fun i => decide (i ∈ S)).map fun i => insert i L).map v.key := by
  unfold picks
  conv_lhs => arg 2; arg 2; rw [View.key]
  simp [Function.comp_def,add_key]

theorem product_key (l t : List (Finset I)) :
    l.map v.key ×ˢ t.map v.key = (l ×ˢ t).map (encode v) := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    rw [List.map_cons,List.product_cons,List.product_cons,List.map_append,ih]
    simp [Function.comp_def,encode]

variable [Fintype I]

theorem extensions_key (S L R : Finset I) :
    extensions (ground v) (v.key S) (v.key L) (v.key R) =
      (Prepare.extensions v.order S L R).map (encode v) := by
  rw [extensions,neg_key,picks_key,picks_key,product_key]
  simp only [Finset.mem_compl,Prepare.extensions]

theorem rounds_fixed (g : Word) (r : Ask) (S L R : Word)
    (ha : advance g r S L R = (L,R)) (k : ℕ) :
    rounds g r S k L R = (L,R) := by
  induction k with
  | zero => rfl
  | succ n ih => rw [rounds,ha]; exact ih

variable [Field K] {n : I → ℕ} {T : Tensor K n} {r : Ask} {v}

theorem first_key (h : Accurate v T r) (a : ℕ) (l : List (Prepare.Pair I)) :
    (((l.map (encode v)).filter fun p => decide (a < test r p.1 p.2)).head?) =
      ((High.Query.tryList (Prepare.tryPair a) l).run (Prepare.oracle T)).map (encode v) := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    rw [List.map_cons,List.filter_cons,High.Query.tryList,High.Query.run_bind,
      Prepare.tryPair,High.Query.run_map,Prepare.ask_run]
    have he : test r (encode v p).1 (encode v p).2 = min (partialRank T p.1 p.2) 5 :=
      h.test_key _ _
    rw [he]
    by_cases ha : a < min (partialRank T p.1 p.2) 5
    · rw [ite_eq_left ha,ite_eq_left (decide_eq_true ha)]
      rfl
    · rw [ite_eq_right ha,ite_eq_right (mt of_decide_eq_true ha)]
      exact ih

theorem improving_key (h : Accurate v T r) (S L R : Finset I) :
    (improving (ground v) r (v.key S) (v.key L) (v.key R)).head? =
      ((Prepare.extend v.order S L R).run (Prepare.oracle T)).map (encode v) := by
  rw [improving,extensions_key,first_key h,Prepare.extend,High.Query.run_bind,Prepare.ask_run,
    h.test_key]
  rfl

theorem rounds_key (h : Accurate v T r) (S L R : Finset I) (k : ℕ) :
    rounds (ground v) r (v.key S) k (v.key L) (v.key R) =
      encode v ((Prepare.grow v.order S k L R).run (Prepare.oracle T)) := by
  induction k generalizing L R with
  | zero => rfl
  | succ k ih =>
    rw [rounds,advance,List.headD_eq_head?_getD,improving_key h,
      Prepare.grow,High.Query.run_bind]
    cases he : (Prepare.extend v.order S L R).run (Prepare.oracle T) with
    | some p => exact ih _ _
    | none =>
      refine rounds_fixed (ground v) r (v.key S) (v.key L) (v.key R) ?_ k
      rw [advance,List.headD_eq_head?_getD,improving_key h,he]
      rfl

theorem grow_key (h : Accurate v T r) (S L R : Finset I) {k : ℕ} (hk : k ≤ 3) :
    grow (ground v) r (v.key S) k (v.key L) (v.key R) =
      encode v ((Prepare.grow v.order S k L R).run (Prepare.oracle T)) := by
  rw [grow,min_eq_left hk,rounds_key h]

end TTOrder.FlatGrow
