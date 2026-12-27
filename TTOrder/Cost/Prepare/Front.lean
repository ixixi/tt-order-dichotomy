module

public import TTOrder.Cost.Prepare.Row
public import TTOrder.Upper.Search.Stage

/-! Expose reached rows in breadth-first order. The list of children
is computed directly from the instruction, without enumerating subsets
of the ground set. Previously prepared rows are never queried again. -/

@[expose] public section
namespace TTOrder.Prepare
open Finset Search High

abbrev Plans (I : Type) := Finset I → Ask I (Node I)
abbrev Rows (I : Type) := Finset I → Node I

structure Front (I : Type) where
  keys : List (Finset I)
  data : Rows I

variable {I : Type} [DecidableEq I] {G S J : Finset I}

def children (w : List I) (S : Finset I) (a : Node I) :=
  if a.children.card = 0 then []
  else if a.children.card = 1 then [a.children.biUnion id]
  else (w.map S.erase).filter fun U => decide (U ∈ a.children)

theorem children_rule {K : Type} [Field K] [Fintype I] {n : I → ℕ}
    {T : Tensor K n} {m : Memo I} {H : Finset I} {k : ℕ} {a : Node I} {w : List I}
    (hw : w.toFinset = univ) (h : Rule T m J H S k a) :
    (children w S a).toFinset = a.children := by
  rw [children]
  split
  next he => simp [card_eq_zero.mp he]
  split
  next he =>
    obtain ⟨Y,hy⟩ := card_eq_one.mp he
    simp [hy]
  next h0 h1 =>
    cases h with
    | split h =>
      ext U
      simp only [List.mem_toFinset,List.mem_filter,decide_eq_true_eq,and_iff_right_iff_imp]
      intro hu
      obtain ⟨i,_,rfl⟩ := mem_image.mp hu
      exact List.mem_map.mpr ⟨i,List.mem_toFinset.mp (hw.symm ▸ mem_univ i),rfl⟩
    | _ => simp [stop,step] at h0 h1

def next (w : List I) (G : Finset I) (f : Front I) :=
  (G :: f.keys.flatMap (fun S => children w S (f.data S))).dedup

def fresh (f : Front I) (l : List (Finset I)) :=
  l.filter fun S => decide (S ∉ f.keys)

theorem fresh_eq (f : Front I) (l : List (Finset I)) :
    (fresh f l).toFinset = l.toFinset \ f.keys.toFinset := by
  ext
  simp [fresh]

variable (q : Plans I) (r : Answer I)

def issued (S : Finset I) := (q S).run r

def fetch (a : Rows I) : List (Finset I) → Ask I (Rows I)
  | [] => .done a
  | S::l => (q S).bind fun x => (fetch a l).map fun b => Function.update b S x

theorem fetch_eq (a : Rows I) (l : List (Finset I)) (S : Finset I) :
    (fetch q a l).run r S = if S ∈ l then issued q r S else a S := by
  induction l with
  | nil => simp [fetch,Query.run]
  | cons X l ih =>
    rw [fetch,Query.run_bind,Query.run_map]
    by_cases e : S = X
    · simp [e,issued]
    · simp only [Function.update_of_ne e,ih,List.mem_cons,e,false_or]

theorem fetch_tests (a : Rows I) (l : List (Finset I)) (c : ℕ)
    (h : ∀ S ∈ l, (q S).tests r ≤ c) :
    (fetch q a l).tests r ≤ l.length*c := by
  induction l with
  | nil => simp [fetch,Query.tests]
  | cons S l ih =>
    rw [fetch,Query.tests_bind,Query.tests_map,List.length_cons,Nat.succ_mul,Nat.add_comm]
    exact Nat.add_le_add (ih (fun X hx => h X (List.mem_cons_of_mem S hx))) (h S List.mem_cons_self)

def front (w : List I) (G : Finset I) : ℕ → Ask I (Front I)
  | 0 => (q G).map fun x => ⟨[G],Function.update (fun _ => stop I) G x⟩
  | t+1 => (front w G t).bind fun f =>
    let l := next w G f
    (fetch q f.data (fresh f l)).map fun a => ⟨l,a⟩

structure Accurate (G : Finset I) (t : ℕ) (f : Front I) : Prop where
  keys : f.keys.toFinset = reached (issued q r) G t
  nodup : f.keys.Nodup
  data : ∀ S ∈ reached (issued q r) G t, f.data S = issued q r S

variable {q r} {w : List I}

theorem Accurate.next_eq {f : Front I} {t : ℕ} (h : Accurate q r G t f)
    (hc : ∀ S ∈ reached (issued q r) G t,
      (children w S (issued q r S)).toFinset = (issued q r S).children) :
    (next w G f).toFinset = reached (issued q r) G (t+1) := by
  have he (S : Finset I) : S ∈ f.keys ↔ S ∈ reached (issued q r) G t := by
    rw [← h.keys,List.mem_toFinset]
  ext U
  simp only [next,List.mem_toFinset,List.mem_dedup,List.mem_cons,List.mem_flatMap,
    reached,mem_insert,mem_biUnion,he]
  apply or_congr_right
  apply exists_congr
  intro S
  apply and_congr_right
  intro hs
  rw [h.data S hs,← List.mem_toFinset,hc S hs]

theorem front_spec {t c : ℕ}
    (hc : ∀ S ∈ reached (issued q r) G t,
      (children w S (issued q r S)).toFinset = (issued q r S).children)
    (hq : ∀ S ∈ reached (issued q r) G t, (q S).tests r ≤ c) :
    Accurate q r G t ((front q w G t).run r) ∧
    (front q w G t).tests r ≤ (reached (issued q r) G t).card*c := by
  induction t with
  | zero =>
    rw [front,Query.run_map,Query.tests_map]
    constructor
    · refine ⟨by simp [reached],by simp,?_⟩
      simp [reached,issued]
    simpa [reached] using hq G (reached_root _ _ _)
  | succ t ih =>
    have hs := reached_mono (issued q r) G (Nat.le_succ t)
    obtain ⟨h,ht⟩ := ih (fun S hS => hc S (hs hS)) (fun S hS => hq S (hs hS))
    let f := (front q w G t).run r
    let l := next w G f
    have he : l.toFinset = reached (issued q r) G (t+1) := h.next_eq (fun S hS => hc S (hs hS))
    have hn : l.Nodup := List.nodup_dedup _
    have hf : (fresh f l).toFinset = reached (issued q r) G (t+1) \ reached (issued q r) G t := by
      rw [fresh_eq,he,h.keys]
    rw [front,Query.run_bind,Query.tests_bind,Query.run_map,Query.tests_map]
    constructor
    · refine ⟨he,hn,?_⟩
      intro S hS
      change (fetch q f.data (fresh f l)).run r S = _
      simp only [fetch_eq,← List.mem_toFinset,hf,mem_sdiff]
      split
      · rfl
      next hn => exact h.data S (by by_contra h'; exact hn ⟨hS,h'⟩)
    · have hb := fetch_tests q r f.data (fresh f l) c (fun S hS => hq S
        (mem_sdiff.mp (hf ▸ List.mem_toFinset.mpr hS)).1)
      apply (Nat.add_le_add ht hb).trans
      have hn' : (fresh f l).Nodup := List.Nodup.filter _ hn
      rw [← add_mul,← List.toFinset_card_of_nodup hn',hf,card_sdiff_of_subset hs,
        Nat.add_sub_of_le (card_le_card hs)]

end TTOrder.Prepare
