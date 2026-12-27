module

public import TTOrder.Cost.Recover.Correct

/-! A scalar charge even for an unsuccessful proposed order. The cap
bounds every selected minor. For fixed width the descending search
has a fixed number of summands. -/

@[expose] public section
namespace TTOrder.Recover
open Finset Encoding

def stageOps (d D W b : ℕ) :=
  searchOps d D W b + layerOps D b b (Point.ops d W) + D*b*Point.ops d W

def totalOps (d D W b : ℕ) :=
  SweepWork.totalOps 1 d D W 1 + d*stageOps d D W b

variable {I K : Type} [DecidableEq I] [Fintype I] [Field K] [DecidableEq K]
  {n : I → ℕ} {w v : List I} {p b D W : ℕ} {J : Finset I}
  (z : Coord n) (C : Train K n w 1)

theorem build_cost (hn : w.Nodup) (hw : w.toFinset = univ)
    (hp : p ≤ b) (hW : ∀ t ≤ w.length, C.bond t ≤ W) (hd : ∀ i, n i ≤ D)
    (a : Fin p → Cells n J) (hv : v ≠ []) :
    (build z C b a v hv).2 ≤ v.length * stageOps w.length D W b := by
  have hP := point_bound C hW
  induction v generalizing J p with
  | nil => contradiction
  | cons i v ih =>
    by_cases h : v = []
    · subst v
      simp only [build,dite_eq_left rfl,List.length_cons,List.length_nil,zero_add,one_mul]
      exact (Nat.mul_le_mul (Nat.mul_le_mul (hd i) hp) hP).trans (Nat.le_add_left _ _)
    have hc := search_cost z C (insert i J) hW (fun i _ => hd i) b
    have hr := (search_spec z C (insert i J) hn hw b).1.trans_le (min_le_right _ _)
    simp only [build,dite_eq_right h,List.length_cons,Nat.succ_mul v.length]
    rw [add_comm (v.length * _)]
    exact Nat.add_le_add
      ((Nat.add_le_add hc (layerOps_mono (hd i) hp hr hP)).trans (Nat.le_add_right _ _))
      (ih hr _ h)

theorem recover_cost (hn : w.Nodup) (hw : w.toFinset = univ)
    (hb : 1 ≤ b) (hW : ∀ t ≤ w.length, C.bond t ≤ W) (hd : ∀ i, n i ≤ D)
    (hv : v ≠ []) :
    (recover z C b v hv).2 ≤
      SweepWork.totalOps 1 w.length D W 1 + v.length*stageOps w.length D W b := by
  have ht := SweepWork.cut_cost C ∅ hW (fun i _ => hd i) 1
  rw [recover]
  dsimp only
  split
  · exact Nat.add_le_add ht (build_cost z C hn hw hb hW hd _ hv)
  exact ht.trans (Nat.le_add_right _ _)

theorem recovers_cost (hn : w.Nodup) (hw : w.toFinset = univ)
    (hb : 1 ≤ b) (hW : ∀ t ≤ w.length, C.bond t ≤ W) (hd : ∀ i, n i ≤ D)
    (hv : v ≠ []) (hf : Fits C.eval b v) :
    let out := recover z C b v hv
    out.1.eval = C.eval ∧ out.1.Bounded b ∧
      (∀ t ≤ v.length, out.1.bond t = max 1 (cutRank C.eval (v.take t).toFinset)) ∧
      out.2 ≤ totalOps w.length D W b := by
  obtain ⟨he,hu,hr⟩ := recovers z C hn hw hb hv hf
  have hl : v.length = w.length := by
    rw [← List.toFinset_card_of_nodup hn,← List.toFinset_card_of_nodup hf.1,hw,hf.2.1]
  have h := recover_cost z C hn hw hb hW hd hv
  rw [hl] at h
  exact ⟨he,hu,hr,h⟩

end TTOrder.Recover
