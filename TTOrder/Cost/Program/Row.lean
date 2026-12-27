module

public import TTOrder.Upper.Search.Total
public import TTOrder.Cost.SweepWork

/-! Queries for the candidates of one table entry. A repeated cut in
the same entry is charged only once. No rank information is available
to the lookup function outside the queried cuts. -/

@[expose] public section
namespace TTOrder.Program
open Finset Search High
variable {I : Type} [DecidableEq I] {r : Finset I → ℕ} {J S : Finset I}

def gather : List (Finset I) → Query I (Finset I → ℕ)
  | [] => .done fun _ => 0
  | s :: l => .ask s fun k => (gather l).map fun f => Function.update f s k

theorem gather_cost (l : List (Finset I)) : (gather l).tests r = l.length := by
  induction l <;> simp_all only [gather,Query.tests,Query.tests_map,List.length_nil,List.length_cons]

theorem gather_eq (l : List (Finset I)) (h : S ∈ l) :
    (gather l).run r S = min (r S) 5 := by
  induction l with
  | nil => simp at h
  | cons a l ih =>
    rw [gather,Query.run,Query.run_map]
    by_cases e : S = a
    · simp [e]
    rw [Function.update_of_ne e]
    exact ih ((List.mem_cons.mp h).resolve_left e)

def cuts (J : Finset I) (ws : Finset (List I)) :=
  ws.biUnion fun w => (range (w.length+1)).image (cutAt J w)

theorem cuts_card (J : Finset I) (ws : Finset (List I)) {n : ℕ}
    (hn : ∀ w ∈ ws, w.length ≤ n) : (cuts J ws).card ≤ ws.card * (n+1) := by
  refine card_biUnion_le.trans ?_
  rw [← smul_eq_mul,← sum_const]
  exact sum_le_sum fun w hw => card_image_le.trans
    ((card_range _).trans_le (Nat.succ_le_succ (hn w hw)))

theorem lookup_of_cuts {a : Node I} {f : Table I} {v : Finset I → ℕ}
    (h : ∀ s ∈ cuts J (candidates a f), v s = min (r s) 5) :
    lookup v J S a f = lookup r J S a f := by
  classical
  let pick := fun ok : Finset (List I) => if hp : ok.Nonempty then some hp.choose else none
  apply congrArg pick
  apply filter_congr
  intro w hw
  simp only [Walk]
  have e (t : ℕ) (ht : t ≤ w.length) : v (cutAt J w t) = min (r (cutAt J w t)) 5 :=
    h _ (mem_biUnion.mpr ⟨w,hw,mem_image.mpr ⟨t,mem_range.mpr (Nat.lt_succ_iff.mpr ht),rfl⟩⟩)
  refine and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ =>
    forall_congr' fun t => forall_congr' fun ht => ?_
  rw [e t ht]
  omega

noncomputable def entry (J S : Finset I) (a : Node I) (f : Table I) :
    Query I (Option (List I)) :=
  (gather (cuts J (candidates a f)).toList).map fun v => lookup v J S a f

theorem entry_eq (a : Node I) (f : Table I) :
    (entry J S a f).run r = lookup r J S a f := by
  rw [entry,Query.run_map]
  exact lookup_of_cuts fun s hs => gather_eq _ (mem_toList.mpr hs)

def perRow (d : ℕ) := (d * (72 * (d+1)) + 1) * (3*d + 1)

theorem entry_cost [Fintype I] {a : Node I} {f : Table I} (ha : Valid r J S a)
    (hf : ∀ Y ∈ a.children, Correct r J Y (f Y)) :
    (entry J S a f).tests r ≤ perRow (Fintype.card I) := by
  rw [entry,Query.tests_map,gather_cost,length_toList]
  obtain ⟨hc,hl⟩ := candidates_bound ha hf
  exact (cuts_card _ _ hl).trans (Nat.mul_le_mul_right _ hc)

end TTOrder.Program
