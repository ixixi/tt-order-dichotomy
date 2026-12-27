module

public import TTOrder.Cost.Local.Raw
public import TTOrderMachine.Flat.Rational

/-! The keys are pairs of unary coordinates, unary tuples and a permutation
from a fixed alphabet. Arithmetic acts on the value fields of the tables. -/

@[expose] public section
namespace TTOrder.Local

open Cslib.Encoding Turing.MultiTapeTM ComputableInPolyTime

variable {K : Type}

noncomputable abbrev encRKey (j : ℕ) : RKey j ↪ List Bool :=
  encProd encUnary (encProd (encFinite (Perm j)) (encList encUnary))

abbrev encCKey : CKey ↪ List Bool :=
  encProd (encList encUnary) (encProd encUnary encUnary)

noncomputable abbrev encRaw (e : K ↪ List Bool) (j : ℕ) : Raw K j ↪ List Bool :=
  encProd encUnary (encProd (encList (encProd (encRKey j) e)) (encList (encProd encCKey e)))

noncomputable abbrev encCert (e : K ↪ List Bool) (j : ℕ) : Cert K j ↪ List Bool :=
  encProd (Flat.encData e) (encProd (encList encUnary) (encList (encList (encRaw e j))))

noncomputable def rawDecoder {e : K ↪ List Bool} (D : Decoder e) (j : ℕ) :
    Decoder (encRaw e j) :=
  let u := Decoder.unary
  let l := Decoder.list u
  let r := Decoder.pair u (Decoder.pair (Fixed.alphabetDecoder (encFinite (Perm j)) 1) l)
  let c := Decoder.pair l (Decoder.pair u u)
  Decoder.pair u (Decoder.pair (Decoder.list (Decoder.pair r D))
    (Decoder.list (Decoder.pair c D)))

noncomputable def certDecoder {e : K ↪ List Bool} (D : Decoder e) (j : ℕ) :
    Decoder (encCert e j) :=
  Decoder.pair (Flat.dataDecoder D) (Decoder.pair (Decoder.list Decoder.unary)
    (Decoder.list (Decoder.list (rawDecoder D j))))

variable [Field K]

structure Operations (e : K ↪ List Bool) : Prop where
  mul : ComputableInPolyTime (fun p : K × K => p.1 * p.2) (encProd e e) e
  sum : ComputableInPolyTime List.sum (encList e) e
  prod : ComputableInPolyTime List.prod (encList e) e

theorem rational_operations : Operations encRat :=
  ⟨rat_mul,rat_sum,rat_prod⟩

omit [Field K] in
private theorem fold_finite [Finite K] (op : K → K → K) (a : K) :
    ComputableInPolyTime (fun l : List K => l.foldl op a)
      (encList (encFinite K)) (encFinite K) := by
  refine foldl_of_bounded_growth (step := op) (encA := encFinite K) (growth := Nat.card K)
    id' (const a) (of_finite _) ?_
  exact fun _ _ => (length_encFinite_lt _).le.trans (Nat.le_add_left _ _)

theorem finite_operations (K : Type) [Field K] [Finite K] : Operations (encFinite K) := by
  refine ⟨of_finite _,?_,?_⟩
  · convert fold_finite (· + ·) (0 : K) using 1
    exact funext fun _ => List.sum_eq_foldl
  · convert fold_finite (· * ·) (1 : K) using 1
    exact funext fun _ => List.prod_eq_foldl

end TTOrder.Local
