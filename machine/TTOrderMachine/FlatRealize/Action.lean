module

public import TTOrder.Cost.FlatRealize.Action
public import TTOrderMachine.FlatSolve
public import TTOrderMachine.Characters.Matrix
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain

/-! Fixed-size coordinates and actions. Cramer's rule here includes a
singular branch so the time bounds hold on all encoded inputs. -/

@[expose] public section
namespace TTOrder.FlatRealize

open Cslib.Encoding Turing.MultiTapeTM ComputableInPolyTime
open Prepare (Mat)
open Characters (Arithmetic encMat entry_time mul_time mat_time)

variable {K X : Type} [Field K] [DecidableEq K] {j r : ℕ}
  {d : X ↪ List Bool} {e : K ↪ List Bool}
  {M Y : X → Mat K j} {xs : X → List (Mat K j)}

omit [DecidableEq K] in
theorem det_time (op : Arithmetic e) (hm : ComputableInPolyTime M d (encMat j e)) :
    ComputableInPolyTime (fun p => (M p).det) d e := by
  have h := FlatSolve.determinant_time op.toOperations (M := M)
    (fun i k => entry_time hm (const i) (const k))
  simpa only [Recover.det_eval] using h

theorem inv_entry (M : Mat K j) (i k : Fin j) :
    M⁻¹ i k = if decide (M.det = 0) then 0 else
      (Recover.quotient M (Pi.single k 1) i).eval := by
  by_cases h : M.det = 0
  · rw [Matrix.nonsing_inv_apply_not_isUnit M (by simp [h])]
    simp [h]
  · have he : M.mulVec (M⁻¹.mulVec (Pi.single k 1)) = Pi.single k 1 := by
      rw [Matrix.mulVec_mulVec,Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr h),Matrix.one_mulVec]
    simp only [decide_eq_true_eq,h,ite_false,Recover.quotient_eq h he,Matrix.mulVec_single_one]
    rfl

theorem inverse_time (op : Arithmetic e) (hm : ComputableInPolyTime M d (encMat j e)) :
    ComputableInPolyTime (fun p => (M p)⁻¹) d (encMat j e) := by
  refine mat_time ?_
  intro i k
  simp only [inv_entry]
  have h := FlatSolve.quotient_time op.toOperations op.div
    (M := M) (x := fun _ => Pi.single k 1)
    (fun u v => entry_time hm (const u) (const v)) (fun u => const _) i
  exact ite' (decide_eq' (det_time op hm) (const 0)) (const 0) h

omit [DecidableEq K] in
theorem table_time (a : Chart j r)
    (hx : ComputableInPolyTime xs d (encList (encMat j e))) :
    ComputableInPolyTime (fun p => table a (basisAt (xs p))) d (encMat r e) := by
  refine mat_time ?_
  intro i k
  exact entry_time (M := fun p => (xs p).getD k.val 0) (listGetDWithInput hx (const k.val) 0) (const (a i).1) (const (a i).2)

theorem read_time (op : Arithmetic e) (a : Chart j r)
    (hx : ComputableInPolyTime xs d (encList (encMat j e)))
    (hy : ComputableInPolyTime Y d (encMat j e)) (i : Fin r) :
    ComputableInPolyTime (fun p => read a (basisAt (xs p)) (Y p) i) d e := by
  have hi := inverse_time op (table_time a hx)
  have h := mapConst (Finset.univ : Finset (Fin r)).toList (f := fun p k =>
    (table a (basisAt (xs p)))⁻¹ i k * sample a (Y p) k)
    (fun k _ => op.mul.comp ((entry_time hi (const i) (const k)).prod
      (entry_time hy (const (a k).1) (const (a k).2))))
  simpa only [read_apply,Function.comp_def,← List.sum_toFinset _ (Finset.nodup_toList _),
    Finset.toList_toFinset] using op.sum.comp h

theorem action_time (op : Arithmetic e) (a : Chart j r)
    (hx : ComputableInPolyTime xs d (encList (encMat j e)))
    (hm : ComputableInPolyTime M d (encMat j e)) (hy : ComputableInPolyTime Y d (encMat j e)) :
    ComputableInPolyTime (fun p => action a (basisAt (xs p)) (M p) (Y p)) d (encMat r e) := by
  refine mat_time ?_
  intro i k
  have hb := listGetDWithInput hx (const k.val) 0
  exact read_time op a hx (mul_time op (mul_time op hy (inverse_time op hm)) hb) i

variable {cs : X → List K}

theorem scalar_time (op : Arithmetic e) (a : Chart j r)
    (hx : ComputableInPolyTime xs d (encList (encMat j e)))
    (hm : ComputableInPolyTime M d (encMat j e)) (hy : ComputableInPolyTime Y d (encMat j e))
    (hc : ComputableInPolyTime cs d (encList e)) :
    ComputableInPolyTime (fun p =>
      scalar a (basisAt (xs p)) (M p) (fun i => (cs p).getD i.val 0) (Y p)) d e := by
  have hr := mul_time op hy (inverse_time op hm)
  have h := mapConst (Finset.univ : Finset (Fin r)).toList (f := fun p i =>
    read a (basisAt (xs p)) (Y p * (M p)⁻¹) i * (cs p).getD i.val 0)
    (fun i _ => op.mul.comp ((read_time op a hx hr i).prod (listGetDWithInput hc (const i.val) 0)))
  change ComputableInPolyTime (fun p =>
    ∑ i, read a (basisAt (xs p)) (Y p * (M p)⁻¹) i * (cs p).getD i.val 0) d e
  simpa only [Function.comp_def,← List.sum_toFinset _ (Finset.nodup_toList _),
    Finset.toList_toFinset] using op.sum.comp h

theorem plus_time (op : Arithmetic e) (a : Chart j 2)
    (hx : ComputableInPolyTime xs d (encList (encMat j e)))
    (hm : ComputableInPolyTime M d (encMat j e)) (hy : ComputableInPolyTime Y d (encMat j e))
    (hc : ComputableInPolyTime cs d (encList e)) :
    ComputableInPolyTime (fun p =>
      plus a (basisAt (xs p)) (M p) (fun i => (cs p).getD i.val 0) (Y p)) d (encMat 3 e) := by
  refine mat_time ?_
  intro i k
  simp only [plus,LinearMap.coe_mk,AddHom.coe_mk,Matrix.submatrix_apply]
  cases index.symm i <;> cases index.symm k
  · exact entry_time (action_time op a hx hm hy) (const _) (const _)
  · exact const 0
  · exact const 0
  · exact scalar_time op a hx hm hy hc

end TTOrder.FlatRealize
