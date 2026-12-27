module

public import TTOrder.Cost.Queue.Keys

/-! A second pass records a single successful word per key. The local
walk test allows trials from any saved word. A genuine child suffices
for completeness, regardless of the witness chosen in its row. -/

@[expose] public section
namespace TTOrder.Queue

open Finset Search

def Job.pick (q : Job) (s : Word) (l : Batch) : Batch :=
  (l.filter (q.test s)).take 1

def Job.attempt (q : Job) (l : Batch) (s : Word) : Batch :=
  q.pick s ([] :: l.flatMap (q.lift s))

def Job.round (q : Job) (ls l : Batch) := ls.flatMap (q.attempt l)

def Job.bank (q : Job) (ls : Batch) : ℕ → Batch
  | 0 => []
  | t+1 => q.guard (q.round ls (q.bank ls t))

def Job.out (q : Job) : Batch :=
  q.pick q.goal (q.bank (q.keys q.goal.length) (q.goal.length+1))

theorem pick_valid {q : Job} {s y : Word} {l : Batch} (hy : y ∈ q.pick s l) :
    q.test s y = true :=
  (List.mem_filter.mp ((List.take_sublist 1 _).subset hy)).2

theorem picked {q : Job} {s y : Word} {l : Batch} (hy : y ∈ l) (ha : q.test s y = true) :
    ∃ z ∈ q.pick s l, q.test s z = true := by
  have hm := List.mem_filter.mpr ⟨hy,ha⟩
  have hh : q.pick s l ≠ [] := by
    unfold Job.pick
    cases he : l.filter (q.test s) with
    | nil => rw [he] at hm; contradiction
    | cons => simp
  obtain ⟨z,hz⟩ := List.exists_mem_of_ne_nil _ hh
  exact ⟨z,hz,pick_valid hz⟩

theorem round_length (q : Job) (ls l : Batch) : (q.round ls l).length ≤ ls.length := by
  induction ls with
  | nil => exact le_rfl
  | cons y l' ih =>
    rw [Job.round,List.flatMap_cons,List.length_append,List.length_cons]
    exact (Nat.add_le_add (List.length_take_le 1 _) ih).trans_eq (Nat.add_comm ..)

variable {I : Type} [DecidableEq I] [Fintype I] {v : View I} {q : Job}
  {a : Finset I → Node I} {r : Finset I → ℕ} {J G S : Finset I} {N t : ℕ}

namespace Implements

variable (h : Implements q v N r J G a)
include h

theorem fits_round {ls : Batch} (hl : Lists ls v (reached a G G.card)) (l : Batch) :
    FitsSpace N (q.round ls l) := by
  refine ⟨(round_length ..).trans (h.space hl le_rfl).1,?_⟩
  intro y hy
  obtain ⟨s,hs,hy⟩ := List.mem_flatMap.mp hy
  obtain ⟨S,hs',rfl⟩ := (hl.mem _).mp hs
  obtain ⟨hj,hg⟩ := h.schedule.inside hs'
  obtain ⟨w,hw,rfl⟩ := (h.test S hj hg _).mp (pick_valid hy)
  rw [List.length_map]
  refine ⟨hw.length_bound.trans h.size,?_⟩
  intro i hi
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp hi
  exact h.bound _

theorem attempt {l : Batch} (hs : S ∈ reached a G G.card)
    (ind : ∀ Y ∈ (a S).children, Reach r 4 J Y → ∃ w, Walk r 4 J Y w ∧ w.map v.name ∈ l)
    (hr : Reach r 4 J S) :
    ∃ w, Walk r 4 J S w ∧ w.map v.name ∈ q.attempt l (v.key S) := by
  obtain ⟨hj,hg⟩ := h.schedule.inside hs
  have hf : ∃ y ∈ ([] :: l.flatMap (q.lift (v.key S))), q.test (v.key S) y = true := by
    by_cases he : S = J
    · subst S
      obtain ⟨w,hw⟩ := hr
      exact ⟨[],List.mem_cons_self,(h.test _ hj hg _).mpr
        ⟨[],High.walk_nil (High.walk_start hw),rfl⟩⟩
    have hv := h.schedule.valid hs
    obtain ⟨Y,hy,hY⟩ := hv.descend he hr
    obtain ⟨w,hw,hm⟩ := ind Y hy hY
    obtain ⟨u,hu,hU⟩ := hv.ascend Y hy w hw
    exact ⟨_,List.mem_cons_of_mem _ (List.mem_flatMap.mpr
      ⟨_,hm,h.lift S hj hg Y hy w hw u hu⟩),(h.test S hj hg _).mpr ⟨u,hU,rfl⟩⟩
  obtain ⟨y,hy,ht⟩ := hf
  obtain ⟨z,hz,ht⟩ := picked hy ht
  obtain ⟨w,hw,rfl⟩ := (h.test S hj hg _).mp ht
  exact ⟨w,hw,hz⟩

theorem bank {ls : Batch} (hl : Lists ls v (reached a G G.card))
    (hs : S ∈ reached a G G.card) (ht : S.card < t) (hr : Reach r 4 J S) :
    ∃ w, Walk r 4 J S w ∧ w.map v.name ∈ q.bank ls t := by
  induction t generalizing S with
  | zero => omega
  | succ t ih =>
    rw [Job.bank,h.keeps _ (h.fits_round hl _)]
    have aux (Y) (hy : Y ∈ (a S).children) := ih (h.schedule.closed hs hy)
      (lt_of_lt_of_le (card_lt_card ((h.schedule.valid hs).smaller _ hy).2) (Nat.le_of_lt_succ ht))
    obtain ⟨w,hw,hm⟩ := h.attempt hs aux hr
    exact ⟨w,hw,List.mem_flatMap.mpr ⟨_,(hl.mem _).mpr ⟨S,hs,rfl⟩,hm⟩⟩

theorem answer (y : Word) (hy : y ∈ q.out) : ∃ w, Walk r 4 J G w ∧ w.map v.name = y := by
  have hh := pick_valid (q := q) (s := q.goal) hy
  rw [h.goal] at hh
  exact (h.test _ h.schedule.start le_rfl _).mp hh

theorem complete (hr : Reach r 4 J G) : q.out ≠ [] := by
  have ht : G.card < q.goal.length+1 := by rw [h.goal,v.length]; omega
  obtain ⟨w,hw,hm⟩ := h.bank h.all_keys (reached_root _ _ _) ht hr
  have he : q.test q.goal (w.map v.name) = true := by
    rw [h.goal]
    exact (h.test _ h.schedule.start le_rfl _).mpr ⟨w,hw,rfl⟩
  obtain ⟨y,hy,_⟩ := picked hm he
  exact List.ne_nil_of_mem hy

end Implements
end TTOrder.Queue
