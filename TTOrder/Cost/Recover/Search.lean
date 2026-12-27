module

public import TTOrder.Cost.Recover.Select

/-! Descend through minor sizes until a witness is found. On a
successful order the threshold is never below the exact rank. -/

@[expose] public section
namespace TTOrder.Recover
open Finset SweepWork

variable {I K : Type} [DecidableEq I] [Fintype I] [Field K] [DecidableEq K]
  {n : I → ℕ} {w : List I} {D W : ℕ}
  (z : Coord n) (C : Train K n w 1) (J : Finset I)

def search : ℕ → Frame n × ℕ
  | 0 => (⟨0,fun i => Fin.elim0 i⟩,0)
  | j+1 =>
    let a := test J Jᶜ [] (j+1) C
    match a.1 with
    | some x => (materialize z w x.2,a.2 + (j+1)*(w.map n).sum)
    | none =>
      let b := search j
      (b.1,a.2+b.2)

theorem search_spec (hn : w.Nodup) (hw : w.toFinset = univ) (b : ℕ) :
    let F := (search z C J b).1
    F.r = min (cutRank C.eval J) b ∧ (F.matrix J C.eval).det ≠ 0 := by
  induction b with
  | zero =>
    rw [search]
    dsimp only
    refine ⟨by simp,?_⟩
    rw [Matrix.det_isEmpty]
    exact one_ne_zero
  | succ j ih =>
    have ht := cut_decision C J hn hw (j+1)
    rw [search]
    dsimp only
    cases h : (test J Jᶜ [] (j+1) C).1 with
    | none =>
      have hl : ¬ j+1 ≤ cutRank C.eval J := by rw [← ht,h]; simp
      dsimp only
      rw [show min (cutRank C.eval J) (j+1) = min (cutRank C.eval J) j by omega]
      exact ih
    | some x =>
      have hl := ht.mp (by rw [h]; rfl)
      exact ⟨(min_eq_right hl).symm,selected J z C hn hw h⟩

def searchOps (d D W b : ℕ) := capOps d D W b + b*(d*D)

theorem search_cost (hw : ∀ t ≤ w.length, C.bond t ≤ W)
    (hd : ∀ i ∈ w, n i ≤ D) (b : ℕ) :
    (search z C J b).2 ≤ searchOps w.length D W b := by
  have hl : (w.map n).sum ≤ w.length*D := by
    have h := List.sum_le_length_nsmul (w.map n) D (by
      intro x hx
      obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hx
      exact hd _ hi)
    simpa only [List.length_map,smul_eq_mul] using h
  induction b with
  | zero => simp [search,searchOps,capOps]
  | succ j ih =>
    have ht := cut_cost C J hw hd (j+1)
    rw [search,searchOps,capOps]
    dsimp only
    cases (test J Jᶜ [] (j+1) C).1 with
    | none =>
      rw [add_assoc]
      exact Nat.add_le_add ht (ih.trans (Nat.add_le_add_left
        (Nat.mul_le_mul_right _ (Nat.le_succ j)) _))
    | some x =>
      exact Nat.add_le_add (ht.trans (Nat.le_add_right _ _)) (Nat.mul_le_mul_left _ hl)

end TTOrder.Recover
