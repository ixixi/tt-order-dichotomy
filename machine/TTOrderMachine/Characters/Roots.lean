module

public import TTOrder.Cost.Characters.Records
public import TTOrderMachine.LocalTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Rat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Sqrt
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary

/-! Root lists under the standard bit encodings. The two rational
candidates use binary square root on the numerator and denominator. -/

@[expose] public section
namespace TTOrder.Characters

open Cslib.Encoding Turing.MultiTapeTM ComputableInPolyTime

theorem sqrt_time : ComputableInPolyTime Rat.sqrt encRat encRat := by
  have hn := intBin_natCast.comp (binary_sqrt.comp (intBin_toNat.comp rat_num))
  have hd := intBin_natCast.comp (binary_sqrt.comp rat_den)
  exact (rat_divInt' hn hd).of_enc_eq fun x => congrArg encRat (Rat.divInt_ofNat _ _).symm

theorem candidate_time :
    ComputableInPolyTime candidate (encProd encRat encRat) (encList encRat) := by
  have hc := fst encRat encRat
  have hd := snd encRat encRat
  have hy := sqrt_time.comp (rat_add' (rat_mul' hd hd) (rat_mul' (const 4) hc))
  have hx := rat_div' (rat_add' hd hy) (const 2)
  have hz := rat_div' (rat_sub' hd hy) (const 2)
  have hl := (cons encRat).comp (hx.prod (const []))
  have hr := (cons encRat).comp (hx.prod ((cons encRat).comp (hz.prod (const []))))
  exact ite' (decide_eq' hx hz) hl hr

theorem rationalRoots_time :
    ComputableInPolyTime rationalRoots (encProd encRat encRat) (encList encRat) := by
  have hp := fst (encProd encRat encRat) encRat
  have ht := snd (encProd encRat encRat) encRat
  exact filterWithInput (test := fun c t => decide (t*t = c.1+c.2*t)) candidate_time
    (decide_eq' (rat_mul' ht ht) (rat_add' (fst' hp) (rat_mul' (snd' hp) ht)))

theorem finiteRoots_time (K : Type) [Field K] [Fintype K] [DecidableEq K] :
    ComputableInPolyTime (finiteRoots K) (encProd (encFinite K) (encFinite K))
      (encList (encFinite K)) :=
  of_finite _

structure Arithmetic {K : Type} [Field K] (e : K ↪ List Bool) : Prop extends Local.Operations e where
  add : ComputableInPolyTime (fun x : K × K => x.1+x.2) (encProd e e) e
  sub : ComputableInPolyTime (fun x : K × K => x.1-x.2) (encProd e e) e
  div : ComputableInPolyTime (fun x : K × K => x.1/x.2) (encProd e e) e

theorem rational_arithmetic : Arithmetic encRat :=
  ⟨Local.rational_operations,rat_add,rat_sub,rat_div⟩

theorem finite_arithmetic (K : Type) [Field K] [Finite K] : Arithmetic (encFinite K) :=
  ⟨Local.finite_operations K,of_finite _,of_finite _,of_finite _⟩

end TTOrder.Characters
