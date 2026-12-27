module

public import TTOrder.Cost.Prepare.Last

/-! Each round asks for the current lower bound and then tries at
most (d+1)^2 one-axis or two-axis extensions. A failed round proves
that the current pair already witnesses the cut rank. -/

@[expose] public section
namespace TTOrder.Prepare
open Finset High

variable {I K : Type} [DecidableEq I] [Field K] {n : I → ℕ}
  {S L R : Finset I} {w : List I}

abbrev Pair (I : Type) := Finset I × Finset I

def extensions (w : List I) (S L R : Finset I) : List (Pair I) :=
  (L :: (w.filter fun i => decide (i ∈ S)).map fun i => insert i L) ×ˢ
    (R :: (w.filter fun i => decide (i ∉ S)).map fun i => insert i R)

theorem length_extensions (w : List I) (S L R : Finset I) :
    (extensions w S L R).length ≤ (w.length+1)*(w.length+1) := by
  simp only [extensions,List.length_product,List.length_cons,List.length_map]
  exact Nat.mul_le_mul (Nat.succ_le_succ (List.length_filter_le _ _))
    (Nat.succ_le_succ (List.length_filter_le _ _))

theorem extension_ok (hl : L ⊆ S) (hr : Disjoint S R) {p : Pair I}
    (hp : p ∈ extensions w S L R) :
    L ⊆ p.1 ∧ R ⊆ p.2 ∧ p.1 ⊆ S ∧ Disjoint S p.2 ∧
    p.1.card ≤ L.card+1 ∧ p.2.card ≤ R.card+1 := by
  obtain ⟨A,B⟩ := p
  obtain ⟨ha,hb⟩ := List.mem_product.mp hp
  have h₁ : L ⊆ A ∧ A ⊆ S ∧ A.card ≤ L.card+1 := by
    rcases List.mem_cons.mp ha with rfl|ha
    · exact ⟨Subset.refl _,hl,Nat.le_succ _⟩
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ha
    exact ⟨subset_insert _ _,insert_subset (of_decide_eq_true (List.mem_filter.mp hi).2) hl,
      card_insert_le ..⟩
  have h₂ : R ⊆ B ∧ Disjoint S B ∧ B.card ≤ R.card+1 := by
    rcases List.mem_cons.mp hb with rfl|hb
    · exact ⟨Subset.refl _,hr,Nat.le_succ _⟩
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hb
    exact ⟨subset_insert _ _,disjoint_insert_right.mpr
      ⟨of_decide_eq_true (List.mem_filter.mp hi).2,hr⟩,card_insert_le ..⟩
  exact ⟨h₁.1,h₂.1,h₁.2.1,h₂.2.1,h₁.2.2,h₂.2.2⟩

def tryPair (a : ℕ) (p : Pair I) : Ask I (Option (Pair I)) :=
  (ask p.1 p.2).map fun b => if a < b then some p else none

def extend (w : List I) (S L R : Finset I) : Ask I (Option (Pair I)) :=
  (ask L R).bind fun a => Query.tryList (tryPair a) (extensions w S L R)

def grow (w : List I) (S : Finset I) : ℕ → Finset I → Finset I → Ask I (Pair I)
  | 0,L,R => .done (L,R)
  | k+1,L,R =>
    (extend w S L R).bind fun
      | none => .done (L,R)
      | some p => grow w S k p.1 p.2

def roundCalls (d : ℕ) := 1 + (d+1)*(d+1)

theorem extend_tests (w : List I) (S L R : Finset I) (r : Answer I) :
    (extend w S L R).tests r ≤ roundCalls w.length := by
  rw [extend,Query.tests_bind,ask_tests]
  apply Nat.add_le_add_left
  refine (Query.tryList_tests (d := 1) (fun x => ?_)).trans ?_
  · rw [tryPair,Query.tests_map,ask_tests]
  rw [Nat.mul_one]
  exact length_extensions _ _ _ _

theorem grow_tests (w : List I) (S L R : Finset I) (k : ℕ) (r : Answer I) :
    (grow w S k L R).tests r ≤ k * roundCalls w.length := by
  induction k generalizing L R with
  | zero => simp [grow,Query.tests]
  | succ k ih =>
    rw [grow,Query.tests_bind,Nat.succ_mul,add_comm (k * _)]
    apply Nat.add_le_add (extend_tests w S L R r)
    cases (extend w S L R).run r with
    | none => exact Nat.zero_le _
    | some p => exact ih _ _

variable [Fintype I] {T : Tensor K n}

theorem extend_some {p : Pair I} (hl : L ⊆ S) (hr : Disjoint S R)
    (hg : cutRank T S ≤ 4)
    (h : (extend w S L R).run (oracle T) = some p) :
    p ∈ extensions w S L R ∧ partialRank T L R < partialRank T p.1 p.2 := by
  rw [extend,Query.run_bind,ask_run] at h
  obtain ⟨y,hy,he⟩ := Query.tryList_some h
  rw [tryPair,Query.run_map,ask_run] at he
  split at he
  next hlt =>
    cases he
    have := partialRank_sound T hl hr
    exact ⟨hy,by omega⟩
  contradiction

variable [Infinite K]

theorem extend_none (hw : w.toFinset = univ) (hl : L ⊆ S) (hr : Disjoint S R)
    (hg : cutRank T S ≤ 4)
    (h : (extend w S L R).run (oracle T) = none) :
    partialRank T L R = cutRank T S := by
  rw [extend,Query.run_bind,ask_run] at h
  have hmax (p : Pair I) (hp : p ∈ extensions w S L R) :
      ¬ partialRank T L R < partialRank T p.1 p.2 := by
    have he := Query.tryList_none h p hp
    rw [tryPair,Query.run_map,ask_run] at he
    split at he
    · contradiction
    have := partialRank_sound T hl hr
    omega
  have hall (i : I) : i ∈ w := List.mem_toFinset.mp (by rw [hw]; exact mem_univ _)
  refine (partialRank_sound T hl hr).eq_or_lt.resolve_right ?_
  intro hlt
  rcases gain_local T hl hr hlt with ⟨i,hi,_,h₁⟩|⟨i,hi,_,h₁⟩|⟨i,hi,_,j,hj,_,h₁⟩
  · exact hmax (insert i L,R) (List.mem_product.mpr ⟨List.mem_cons_of_mem _
      (List.mem_map.mpr ⟨i,List.mem_filter.mpr ⟨hall i,decide_eq_true hi⟩,rfl⟩),
      List.mem_cons_self⟩) h₁
  · exact hmax (L,insert i R) (List.mem_product.mpr ⟨List.mem_cons_self,
      List.mem_cons_of_mem _ (List.mem_map.mpr
        ⟨i,List.mem_filter.mpr ⟨hall i,decide_eq_true hi⟩,rfl⟩)⟩) h₁
  · exact hmax (insert i L,insert j R) (List.mem_product.mpr
      ⟨List.mem_cons_of_mem _ (List.mem_map.mpr
        ⟨i,List.mem_filter.mpr ⟨hall i,decide_eq_true hi⟩,rfl⟩),
       List.mem_cons_of_mem _ (List.mem_map.mpr
        ⟨j,List.mem_filter.mpr ⟨hall j,decide_eq_true hj⟩,rfl⟩)⟩) h₁

theorem grow_spec (hw : w.toFinset = univ) (hl : L ⊆ S) (hr : Disjoint S R)
    (hg : cutRank T S ≤ 4) {k : ℕ} (hk : cutRank T S ≤ partialRank T L R + k) :
    let p := (grow w S k L R).run (oracle T)
    Product.Witness T p.1 p.2 S ∧ L ⊆ p.1 ∧ R ⊆ p.2 ∧
      p.1.card ≤ L.card+k ∧ p.2.card ≤ R.card+k := by
  induction k generalizing L R with
  | zero =>
    simp only [grow,Query.run]
    exact ⟨⟨hl,hr,le_antisymm (by omega) (partialRank_sound T hl hr),hg⟩,
      Subset.refl _,Subset.refl _,le_rfl,le_rfl⟩
  | succ k ih =>
    rw [grow,Query.run_bind]
    cases h : (extend w S L R).run (oracle T) with
    | none =>
      exact ⟨⟨hl,hr,(extend_none hw hl hr hg h).symm,hg⟩,Subset.refl _,Subset.refl _,
        Nat.le_add_right _ _,Nat.le_add_right _ _⟩
    | some y =>
      obtain ⟨hy,hg'⟩ := extend_some hl hr hg h
      obtain ⟨ha,hb,hl',hr',hc,hd⟩ := extension_ok hl hr hy
      obtain ⟨hf,h₁,h₂,h₃,h₄⟩ := ih hl' hr' (by omega)
      dsimp only
      exact ⟨hf,ha.trans h₁,hb.trans h₂,by omega,by omega⟩

end TTOrder.Prepare
