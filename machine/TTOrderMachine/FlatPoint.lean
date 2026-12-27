module

public import TTOrderMachine.FlatPoint.Time
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain

/-! Point evaluation in the input axis order. The input length is an
ordinary unary parameter to the algorithm. It is tied to the decoded
string only in the correctness statements. -/

@[expose] public section
namespace TTOrder.FlatPoint

open Encoding Cslib.Encoding Turing.MultiTapeTM ComputableInPolyTime

variable {K X : Type} {d : X ↪ Bits} {e : K ↪ Bits}

noncomputable def finite (K : Type) [Field K] [Finite K] (N : ℕ) (u : Flat.Data K)
    (x : List ℕ) : K :=
  value (clip (encFinite K) (Nat.card K) N) u x

def rational (N : ℕ) (u : Flat.Data ℚ) (x : List ℕ) : ℚ :=
  value (clip encRat (6*N+11) N) u x

theorem finite_time (K : Type) [Field K] [Finite K] :
    ComputableInPolyTime (fun t : ℕ × Flat.Data K × List ℕ => finite K t.1 t.2.1 t.2.2)
      (encProd encUnary (encProd (Flat.encData (encFinite K)) (encList encUnary))) (encFinite K) :=
  value_time (Local.finite_operations K) (b := fun _ => Nat.card K) (const _)

theorem rational_time :
    ComputableInPolyTime (fun t : ℕ × Flat.Data ℚ × List ℕ => rational t.1 t.2.1 t.2.2)
      (encProd encUnary (encProd (Flat.encData encRat) (encList encUnary))) encRat :=
  value_time Local.rational_operations (b := fun n => 6*n+11)
    (unary_add' (unary_mul' (const 6) id') (const 11))

theorem finite_eq [Field K] [Finite K] {c : Code K} (r : Reader c)
    {s : Bits} {X : Input K} (h : Input.decode r s = some X) (a : Coord X.n) :
    finite K s.length (Flat.data X.train) ((List.finRange X.d).map fun i => (a i).val) =
      X.eval a := by
  have hw := (Input.read_bounds r h).2.2.2.1
  apply value_data
  apply stable_of_length (N := s.length) _ _ _ (fun t ht => (hw t ht).2)
  exact fun v hv => clip_eq hv (fun y _ => (length_encFinite_lt y).le)

theorem rational_eq {s : Bits} {X : Input ℚ} (h : Input.decode ratReader s = some X)
    (a : Coord X.n) :
    rational s.length (Flat.data X.train) ((List.finRange X.d).map fun i => (a i).val) =
      X.eval a := by
  have hw := (Input.read_bounds ratReader h).2.2.2.1
  apply value_data
  apply stable_rational _ _ _ (fun t ht => (hw t ht).2) (Height.input_bounds h)
  exact fun v hv hm => clip_eq hv (fun y hy => (Flat.encRat_le_word y).trans (hm y hy))

end TTOrder.FlatPoint
