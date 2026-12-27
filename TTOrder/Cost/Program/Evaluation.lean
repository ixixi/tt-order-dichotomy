module

public import TTOrder.Cost.Program.Forest
public import TTOrder.Cost.PadTrain

/-! All complete-cut queries of the tables can be answered on the
supplied train. The input alphabet and bonds may first be padded.
Component restrictions and extension fields require no new cores. -/

@[expose] public section
namespace TTOrder.Program

open Finset Search High SweepWork
variable {I K F : Type} [Fintype I] [DecidableEq I] [Field K] [Field F] [DecidableEq K]
  {n : I → ℕ} {w : List I} {D W : ℕ}
  (U : Train K n w 1) (φ : K →+* F)

noncomputable def serve (C : Finset I) (J G : Finset ↥C) (a : Finset ↥C → Node ↥C) :=
  play U (relay C (evaluate J G a))

noncomputable def work (C : Finset I) (keys : Finset (Finset ↥C))
    (m : Memo ↥C) (a : Finset ↥C → Node ↥C) :=
  (serve U C ∅ univ a).2 + ∑ B ∈ keys, (serve U C (m B).left (m B).rightᶜ (m B).plan).2

variable [Infinite F]
theorem serve_eq (hn : w.Nodup) (ha : w.toFinset = univ)
    {x : Coord n} (hx : φ (U.eval x) ≠ 0)
    {C : Finset I} (hc : C ∈ components (fun z => φ (U.eval z)))
    (J G : Finset ↥C) (a : Finset ↥C → Node ↥C) :
    (serve U C J G a).1 =
      Search.run (cutRank (factorOn (fun z => φ (U.eval z)) x C)) J G a := by
  have he := (component_eq (T := fun z => φ (U.eval z)) (x := x) hx hc (evaluate J G a)).1
  rw [show cutRank (fun z => φ (U.eval z)) = cutRank U.eval from
    funext fun s => cutRank_map _ s _] at he
  rw [serve,play_eq U hn ha,he,evaluate_eq]

theorem work_le (hn : w.Nodup) (ha : w.toFinset = univ)
    (hw : ∀ t ≤ w.length, U.bond t ≤ W) (hd : ∀ i ∈ w, n i ≤ D)
    {x : Coord n} (hx : φ (U.eval x) ≠ 0)
    {C : Finset I} (hc : C ∈ components (fun z => φ (U.eval z)))
    (m : Memo ↥C) (a : Finset ↥C → Node ↥C) :
    let T := factorOn (fun z => φ (U.eval z)) x C
    work U C (keys T) m a ≤ calls T m a * capOps w.length D W 5 := by
  let T := factorOn (fun z => φ (U.eval z)) x C
  have eq (J G : Finset ↥C) (d : Finset ↥C → Node ↥C) :
      (serve U C J G d).2 ≤ (evaluate J G d).tests (cutRank T) * capOps w.length D W 5 := by
    have he := (component_eq (T := fun z => φ (U.eval z)) (x := x) hx hc (evaluate J G d)).2
    rw [show cutRank (fun z => φ (U.eval z)) = cutRank U.eval from
      funext fun s => cutRank_map _ s _] at he
    exact (play_cost U hn ha hw hd _).trans_eq (congrArg (· * capOps w.length D W 5) he)
  dsimp only
  rw [work,calls,add_mul,Finset.sum_mul]
  exact Nat.add_le_add (eq _ _ _) (sum_le_sum fun _ _ => eq _ _ _)

theorem total (hn : w.Nodup) (ha : w.toFinset = univ)
    (hw : ∀ t ≤ w.length, U.bond t ≤ W) (hd : ∀ i ∈ w, n i ≤ D)
    {N : ℕ} (hN : Fintype.card I ≤ N)
    {x : Coord n} (hx : φ (U.eval x) ≠ 0)
    (a : Forest I) (m : (C : Finset I) → Memo ↥C)
    (hb : ∀ C ∈ components (fun z => φ (U.eval z)),
      Built (factorOn (fun z => φ (U.eval z)) x C) (m C) (a C))
    (hr : ∑ C ∈ components (fun z => φ (U.eval z)),
      rows (factorOn (fun z => φ (U.eval z)) x C) (m C) (a C) ≤ rowBound N) :
    ∑ C ∈ components (fun z => φ (U.eval z)),
      work U C (keys (factorOn (fun z => φ (U.eval z)) x C)) (m C) (a C) ≤
      rowBound N * perRow N * capOps w.length D W 5 := by
  refine le_trans ?_ (Nat.mul_le_mul_right _ (all_calls hN (T := fun z => φ (U.eval z))
    (x := x) hx a m hb hr))
  rw [Finset.sum_mul]
  exact sum_le_sum fun _ hc => work_le U φ hn ha hw hd hx hc _ _

end TTOrder.Program
