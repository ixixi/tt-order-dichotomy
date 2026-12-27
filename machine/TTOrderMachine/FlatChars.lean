module

public import TTOrder.Cost.FlatChars.Coeffs
public import TTOrderMachine.Characters
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain

/-! Enumerate the coefficient lists of all character records in the
order returned by the field's quadratic root procedure. -/

@[expose] public section
namespace TTOrder.FlatChars

open Characters Cslib.Encoding Turing.MultiTapeTM ComputableInPolyTime

variable {K : Type} [Field K] [DecidableEq K] {e : K ↪ List Bool}

theorem coeffs_time (op : Arithmetic e) {roots : K × K → List K}
    (h : ComputableInPolyTime roots (encProd e e) (encList e)) (j : ℕ) :
    ComputableInPolyTime (fun xs : List (Prepare.Mat K j) => (records roots xs).map (coeffs xs))
      (encList (encMat j e)) (encList (encList e)) := by
  have hs := fst (encList (encMat j e)) (encRecord j e)
  exact mapWithInput (f := coeffs) (records_time op h j)
    (mapWithInput (f := fun p : List (Mat K j) × Record K j => read p.2) hs
      ((read_time op j).comp ((snd' (fst' id')).prod (snd' id'))))

theorem rational_coeffs_time (j : ℕ) :
    ComputableInPolyTime (fun xs : List (Prepare.Mat ℚ j) =>
      (records rationalRoots xs).map (coeffs xs))
      (encList (encMat j encRat)) (encList (encList encRat)) :=
  coeffs_time rational_arithmetic rationalRoots_time j

theorem finite_coeffs_time (K : Type) [Field K] [Fintype K] [DecidableEq K] (j : ℕ) :
    ComputableInPolyTime (fun xs : List (Prepare.Mat K j) =>
      (records (finiteRoots K) xs).map (coeffs xs))
      (encList (encMat j (encFinite K))) (encList (encList (encFinite K))) :=
  coeffs_time (finite_arithmetic K) (finiteRoots_time K) j

end TTOrder.FlatChars
