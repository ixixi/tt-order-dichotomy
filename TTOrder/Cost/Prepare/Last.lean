module

public import TTOrder.Cost.Prepare.Query

/-! The first decisions of a table row. Two queries suffice for each
possible last axis. An unsuccessful search proves the hypothesis used
by the subsequent block-removal rules. -/

@[expose] public section
namespace TTOrder.Prepare
open Finset Search High

variable {I K : Type} [DecidableEq I] [Fintype I] [Field K] {n : I → ℕ}

def tryLast (S : Finset I) (i : I) : Ask I (Option I) :=
  (ask (S.erase i) (S.erase i)ᶜ).bind fun a =>
    (ask (S.erase i) Sᶜ).map fun b => if a ≤ 4 ∧ a = b then some i else none

theorem tryLast_tests (S : Finset I) (i : I) (r : Answer I) :
    (tryLast S i).tests r = 2 := by
  rw [tryLast,Query.tests_bind,Query.tests_map,ask_tests,ask_tests]

theorem tryLast_run (S : Finset I) (i : I) (T : Tensor K n) :
    (tryLast S i).run (oracle T) =
    if cutRank T (S.erase i) ≤ 4 ∧ partialRank T (S.erase i) Sᶜ = cutRank T (S.erase i)
      then some i else none := by
  rw [tryLast,Query.run_bind,Query.run_map,cut_run,ask_run]
  split_ifs <;> first | rfl | omega

def single (w : List I) (J S : Finset I) : Ask I (Option I) :=
  Query.tryList (tryLast S) (w.filter fun i => decide (i ∈ S \ J))

variable {w : List I} {J S : Finset I} {T : Tensor K n}

theorem single_tests (w : List I) (J S : Finset I) (r : Answer I) :
    (single w J S).tests r ≤ w.length * 2 :=
  (Query.tryList_tests (f := tryLast S) (fun x => (tryLast_tests S x r).le)).trans
    (Nat.mul_le_mul_right _ (List.length_filter_le _ _))

theorem single_some {i : I} (h : (single w J S).run (oracle T) = some i) :
    i ∈ S \ J ∧ cutRank T (S.erase i) ≤ 4 ∧
      partialRank T (S.erase i) Sᶜ = cutRank T (S.erase i) := by
  obtain ⟨x,hx,he⟩ := Query.tryList_some h
  rw [tryLast_run] at he
  split at he
  next hc =>
    cases he
    exact ⟨of_decide_eq_true (List.mem_filter.mp hx).2,hc⟩
  contradiction

theorem single_none (hw : w.toFinset = univ) (h : (single w J S).run (oracle T) = none) :
    Window.NoSingle T J S := by
  intro i hi h4 he
  have hm : i ∈ w := List.mem_toFinset.mp (by rw [hw]; exact mem_univ _)
  have ht := Query.tryList_none h i (List.mem_filter.mpr ⟨hm,decide_eq_true hi⟩)
  rw [tryLast_run,ite_eq_left ⟨h4,he⟩] at ht
  contradiction

/-- A missing node indicates that the short witness search is needed. -/
def gate (w : List I) (J S : Finset I) : Ask I (Option (Node I)) :=
  if S = J then .done (some (stop I))
  else (ask S Sᶜ).bind fun a =>
    if 4 < a then .done (some (stop I))
    else (single w J S).map fun y =>
      y.map fun i => step (S.erase i) (fun u => {u ++ [i]})

def gateCalls (d : ℕ) := 1 + d*2

theorem gate_tests (w : List I) (J S : Finset I) (r : Answer I) :
    (gate w J S).tests r ≤ gateCalls w.length := by
  rw [gate]
  split
  · exact Nat.zero_le _
  rw [Query.tests_bind,ask_tests]
  split
  · exact Nat.le_add_right _ _
  rw [Query.tests_map]
  exact Nat.add_le_add_left (single_tests w J S r) _

theorem gate_some {a : Node I} (h : (gate w J S).run (oracle T) = some a)
    (m : Memo I) (H : Finset I) (k : ℕ) : Rule T m J H S k a := by
  rw [gate] at h
  split at h
  next he => cases h; exact .finish (.inl he)
  rw [Query.run_bind,cut_run] at h
  split at h
  next he => cases h; exact .finish (.inr (by omega))
  next he =>
    rw [Query.run_map] at h
    obtain ⟨i,hi,rfl⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨hm,_,hc⟩ := single_some hi
    exact .last i hm (by omega) hc

theorem gate_none (hw : w.toFinset = univ) (h : (gate w J S).run (oracle T) = none) :
    S ≠ J ∧ cutRank T S ≤ 4 ∧ Window.NoSingle T J S := by
  rw [gate] at h
  split at h
  · contradiction
  rw [Query.run_bind,cut_run] at h
  split at h
  · contradiction
  rw [Query.run_map,Option.map_eq_none_iff] at h
  exact ⟨by assumption,by omega,single_none hw h⟩

end TTOrder.Prepare
