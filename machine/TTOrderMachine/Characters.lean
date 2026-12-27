module

public import TTOrderMachine.Characters.Matrix
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain

/-! Enumerate character records from a spanning list. The running
time covers arbitrary input lists, including those with no usable
generator. Correctness on a two-dimensional algebra is records_perm. -/

@[expose] public section
namespace TTOrder.Characters

open Cslib.Encoding Turing.MultiTapeTM ComputableInPolyTime

variable {K : Type} [Field K] [DecidableEq K] {e : K ↪ List Bool}

theorem sites_time (op : Arithmetic e) (j : ℕ) :
    ComputableInPolyTime (sites (K := K) (j := j)) (encList (encMat j e))
      (encList (encChoice j e)) := by
  let f (Y : Mat K j) := (Finset.univ : Finset (Site j)).toList.map fun p => (Y,p)
  have ha := snd (encList (encMat j e)) (encMat j e)
  have hz := mapConst (Finset.univ : Finset (Site j)).toList
    (f := fun q : List (Mat K j) × Mat K j => fun p => (q.2,p)) (encB := encChoice j e)
    (fun p _ => ha.prod (const p))
  have h := flatMapWithInput (f := fun _ Y => f Y) id' hz
  have hp := snd (encList (encMat j e)) (encChoice j e)
  have hd := delta_time op (snd' hp) (fst' hp)
  exact filterWithInput (test := fun _ a => !(decide (delta a.2 a.1 = 0))) h
    (bool_not.comp (decide_eq' hd (const 0)))

theorem records_time (op : Arithmetic e) {roots : K × K → List K}
    (h : ComputableInPolyTime roots (encProd e e) (encList e)) (j : ℕ) :
    ComputableInPolyTime (records (j := j) roots) (encList (encMat j e))
      (encList (encRecord j e)) := by
  have h₁ := listTakeWithInput (sites_time op j) (const 1)
  have hp := snd (encList (encMat j e)) (encChoice j e)
  have hr := h.comp (poly_time op (snd' hp) (fst' hp))
  have h₂ := mapWithInput (f := fun q : List (Mat K j) × (Mat K j × Site j) =>
    fun t => (q.2,t)) hr ((snd' (fst' id')).prod (snd' id'))
  exact flatMapWithInput (f := fun _ (a : Mat K j × Site j) => (roots (poly a.2 a.1)).map fun t => (a,t)) h₁ h₂

theorem rational_records_time (j : ℕ) :
    ComputableInPolyTime (records (j := j) rationalRoots) (encList (encMat j encRat))
      (encList (encRecord j encRat)) :=
  records_time rational_arithmetic rationalRoots_time j

theorem finite_records_time (K : Type) [Field K] [Fintype K] [DecidableEq K] (j : ℕ) :
    ComputableInPolyTime (records (j := j) (finiteRoots K)) (encList (encMat j (encFinite K)))
      (encList (encRecord j (encFinite K))) :=
  records_time (finite_arithmetic K) (finiteRoots_time K) j

theorem rational_read_time (j : ℕ) :
    ComputableInPolyTime (fun a : Record ℚ j × Mat ℚ j => read a.1 a.2)
      (encProd (encRecord j encRat) (encMat j encRat)) encRat :=
  read_time rational_arithmetic j

theorem finite_read_time (K : Type) [Field K] [Finite K] (j : ℕ) :
    ComputableInPolyTime (fun a : Record K j × Mat K j => read a.1 a.2)
      (encProd (encRecord j (encFinite K)) (encMat j (encFinite K))) (encFinite K) :=
  read_time (finite_arithmetic K) j

end TTOrder.Characters
