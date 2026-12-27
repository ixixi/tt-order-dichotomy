module

public import TTOrder.Cost.Prepare.Sparse

/-! A local interface to the large-family case. All other instructions
are fixed queries, including which instructions to prepare. -/

@[expose] public section
namespace TTOrder.Prepare
open Finset Search High

abbrev Handler (I : Type) := Finset I → Pending I → Ask I (Node I)

variable {I K : Type} [DecidableEq I] [Fintype I] [Field K]
  {n : I → ℕ} {J G S : Finset I} {w : List I} {T : Tensor K n} {m : Memo I}
  {k c : ℕ} {u : Handler I}

def plan (w : List I) (J G : Finset I) (k : ℕ) (u : Handler I) : Plans I :=
  fun S => (row w J Gᶜ S k).bind fun
    | .inl a => .done a
    | .inr p => u S p

def Handles (T : Tensor K n) (m : Memo I) (J G : Finset I) (k c : ℕ) (u : Handler I) :=
  ∀ S, J ⊆ S → S ⊆ G → ∀ p, Ready T J Gᶜ S k p →
    Rule T m J Gᶜ S k ((u S p).run (oracle T)) ∧ (u S p).tests (oracle T) ≤ c

def calls (d a k c : ℕ) := tableBound d (k+k+176) * (rowCalls a k+c+Program.perRow d)

noncomputable def search (w : List I) (J G : Finset I) (k : ℕ) (u : Handler I) :=
  solve (plan w J G k u) w J G

variable [Infinite K]

theorem Handles.local_rule (hu : Handles T m J G k c u)
    (hw : w.toFinset = univ) (hk : 4 ≤ partialRank T J Gᶜ + k)
    (hj : J ⊆ S) (hg : S ⊆ G) :
    Rule T m J Gᶜ S k (issued (plan w J G k u) (oracle T) S) ∧
    (plan w J G k u S).tests (oracle T) ≤ rowCalls w.length k + c := by
  have h := row_spec hw hj (disjoint_compl_right.mono_left hg) hk
  rw [issued,plan,Query.run_bind,Query.tests_bind]
  have ht := row_tests w J Gᶜ S k (oracle T)
  cases he : (row w J Gᶜ S k).run (oracle T) with
  | inl a =>
    rw [he] at h
    exact ⟨h m, Nat.add_le_add ht (Nat.zero_le _)⟩
  | inr p =>
    rw [he] at h
    obtain ⟨hr,hc⟩ := hu S hj hg p h
    exact ⟨hr,Nat.add_le_add ht hc⟩

theorem Handles.program (hu : Handles T m J G k c u)
    (hw : w.toFinset = univ) (hk : 4 ≤ partialRank T J Gᶜ + k) (hj : J ⊆ G) :
    Search.Program T m J G k (issued (plan w J G k u) (oracle T)) :=
  ⟨hj,fun _ hs hg => (hu.local_rule hw hk hs hg).1⟩

theorem Handles.solve (hu : Handles T m J G k c u)
    (hw : w.toFinset = univ) (hk : 4 ≤ partialRank T J Gᶜ + k) (hj : J ⊆ G)
    (ht : T ≠ 0) (single : ∀ i j, SameComponent T i j)
    (hm : Search.Ready T m (G \ J).card) :
    Correct (cutRank T) J G ((search w J G k u).run (oracle T)) ∧
    (search w J G k u).tests (oracle T) ≤ calls (Fintype.card I) w.length k c := by
  have hb := (hu.program hw hk hj).bounded ht single hm
  have hcard := hb.entries
  rw [hb.1.visits] at hcard
  have he := solve_spec (w := w) (c := rowCalls w.length k + c) hb.1
    (fun S h => children_rule hw (hu.local_rule hw hk (hb.1.inside h).1 (hb.1.inside h).2).1)
    (fun S h => (hu.local_rule hw hk (hb.1.inside h).1 (hb.1.inside h).2).2)
  rw [search,he.1]
  exact ⟨hb.1.result,he.2.trans (Nat.mul_le_mul_right _ hcard)⟩

theorem Handles.root (hu : Handles T m ∅ univ 3 c u)
    (hw : w.toFinset = univ) (ht : T ≠ 0) (single : ∀ i j, SameComponent T i j)
    (hm : Search.Ready T m (Fintype.card I)) :
    OrderAnswer T 4 ((search w ∅ univ 3 u).run (oracle T)) ∧
    (search w ∅ univ 3 u).tests (oracle T) ≤ calls (Fintype.card I) w.length 3 c := by
  obtain ⟨hc,h⟩ := hu.solve hw (by simp [partialRank_empty ht]) (empty_subset _) ht single
    (by simpa using hm)
  exact ⟨⟨fun l hl => (walk_univ_iff _ (by decide)).mp (hc.1 l hl),
    hc.2.trans (not_congr (reach_univ_iff _ (by decide)))⟩,h⟩

end TTOrder.Prepare
