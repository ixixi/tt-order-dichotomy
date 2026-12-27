module

public import TTOrder.Cost.Program.Row

/-! Compile the reached layers, from small targets to large ones, to
a single adaptive sequence of capped rank tests. Queries at one layer
share the cache built at the previous layer, including failed entries. -/

@[expose] public section
namespace TTOrder.Program
open Finset Search High
variable {I : Type} [DecidableEq I] {r : Finset I → ℕ} {J G : Finset I}
  {a : Finset I → Node I}

noncomputable def fill (J : Finset I) (a : Finset I → Node I) (f : Table I) :
    List (Finset I) → Query I (Table I)
  | [] => .done f
  | S::l => (entry J S (a S) f).bind fun x =>
      (fill J a f l).map fun g => Function.update g S x

theorem fill_eq (f : Table I) (l : List (Finset I)) (S : Finset I) :
    (fill J a f l).run r S = if S ∈ l then lookup r J S (a S) f else f S := by
  induction l with
  | nil => simp [fill,Query.run]
  | cons X l ih =>
    rw [fill,Query.run_bind,entry_eq,Query.run_map]
    by_cases e : S = X
    · simp [e]
    · simp only [Function.update_of_ne e,ih,List.mem_cons,e,false_or]

theorem fill_cost (f : Table I) (l : List (Finset I)) (k : ℕ)
    (h : ∀ S ∈ l, (entry J S (a S) f).tests r ≤ k) :
    (fill J a f l).tests r ≤ l.length*k := by
  induction l with
  | nil => simp [fill,Query.tests]
  | cons S l ih =>
    rw [fill,Query.tests_bind,Query.tests_map,List.length_cons,Nat.succ_mul,Nat.add_comm]
    exact Nat.add_le_add (ih (fun X hx => h X (List.mem_cons_of_mem S hx))) (h S List.mem_cons_self)

noncomputable def stages (J G : Finset I) (a : Finset I → Node I) : ℕ → Query I (Table I)
  | 0 => .done (fun _ => none)
  | t+1 => (stages J G a t).bind fun f => fill J a f (layer a G t).toList

theorem stages_eq (t : ℕ) : (stages J G a t).run r = cache r J G a t := by
  induction t with
  | zero => rw [stages,Query.run,cache]
  | succ t ih =>
    rw [stages,Query.run_bind,ih,cache]
    funext S
    simp [fill_eq]

noncomputable def evaluate (J G : Finset I) (a : Finset I → Node I) : Query I (Option (List I)) :=
  (stages J G a (G.card+1)).map fun f => f G

theorem evaluate_eq : (evaluate J G a).run r = Search.run r J G a := by
  rw [evaluate,Query.run_map,stages_eq,Search.run]

variable [Fintype I]

theorem stages_cost (h : Schedule r J G a) (t : ℕ) :
    (stages J G a t).tests r ≤ (∑ i ∈ range t, (layer a G i).card) * perRow (Fintype.card I) := by
  induction t with
  | zero => simp [stages,Query.tests]
  | succ t ih =>
    rw [stages,Query.tests_bind,stages_eq,sum_range_succ,add_mul]
    apply Nat.add_le_add ih
    rw [← length_toList (layer a G t)]
    apply fill_cost
    intro S hS
    obtain ⟨hs,e⟩ := mem_filter.mp (mem_toList.mp hS)
    apply entry_cost (h.valid hs)
    intro Y hy
    exact h.entry (h.closed hs hy) ((card_lt_card ((h.valid hs).smaller Y hy).2).trans_eq e)

theorem evaluate_cost (h : Schedule r J G a) :
    (evaluate J G a).tests r ≤ (reached a G G.card).card * perRow (Fintype.card I) := by
  rw [evaluate,Query.tests_map,← h.visits]
  exact stages_cost h _

end TTOrder.Program
