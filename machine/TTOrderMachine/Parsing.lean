module

public import TTOrderMachine.Parsing.Body
public import TTOrderMachine.Parsing.Scalar
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain

/-! Polynomial-time decoding of the explicit TT bit format. The unchecked
candidate may use capped dimensions or default scalar values. It is
accepted exactly when its shape is legal and its canonical encoding
equals the entire original string. -/

@[expose] public section
namespace TTOrder.Parsing

open Encoding Cslib.Encoding Turing.MultiTapeTM ComputableInPolyTime

variable {K X : Type} {c : Code K} {e : K ↪ Bits} {d : X ↪ Bits}

variable (r : Letter c)

def candidate (s : Bits) : Flat.Data K :=
  body r (split s).1 (split s).2

def valid (s : Bits) : Bool :=
  Flat.legal (candidate r s) && decide (Flat.write c (candidate r s) = s)

def parse (s : Bits) : Option (Flat.Data K) :=
  if valid r s then some (candidate r s) else none

theorem candidate_write (u : Flat.Data K) (hu : Flat.legal u = true) :
    candidate r (Flat.write c u) = u := by
  rw [candidate,split_write c u hu]
  exact body_write r u (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hu).1).2

theorem parse_iff (s : Bits) (u : Flat.Data K) :
    parse r s = some u ↔ Flat.legal u = true ∧ Flat.write c u = s := by
  constructor
  · intro h
    unfold parse at h
    split at h
    · rename_i hv
      rw [← Option.some.inj h]
      simpa only [valid,Bool.and_eq_true,decide_eq_true_eq] using hv
    · contradiction
  · rintro ⟨hu,rfl⟩
    simp only [parse,valid,candidate_write r u hu,hu,decide_true,Bool.and_self,ite_true]

theorem parse_eq_decode (reader : Reader c) (s : Bits) :
    parse r s = (Input.decode reader s).map (fun x => Flat.data x.train) := by
  cases h : Input.decode reader s with
  | none =>
    cases he : parse r s with
    | none => rfl
    | some u =>
      obtain ⟨x,hx,_⟩ := (Flat.decode_iff reader s u).mp ((parse_iff r s u).mp he)
      rw [h] at hx
      contradiction
  | some x =>
    exact (parse_iff r s _).mpr ((Flat.decode_iff reader s _).mpr ⟨x,h,rfl⟩)

theorem valid_iff (reader : Reader c) (s : Bits) :
    valid r s = true ↔ ∃ x, Input.decode reader s = some x := by
  constructor
  · intro hv
    have he : parse r s = some (candidate r s) := by simp only [parse,hv,ite_true]
    obtain ⟨x,hx,_⟩ := (Flat.decode_iff reader s _).mp ((parse_iff r s _).mp he)
    exact ⟨x,hx⟩
  · rintro ⟨x,hx⟩
    have h := parse_eq_decode r reader s
    rw [hx,Option.map_some,parse] at h
    split at h
    · assumption
    · contradiction

variable {r : Letter c}

theorem candidate_time (h : Fast r e) :
    ComputableInPolyTime (candidate r) encBits (Flat.encData e) :=
  body_time h (fst' split_time) (snd' split_time)

theorem valid_time (h : Fast r e) : ComputableInPolyTime (valid r) encBits encBool :=
  let hc := candidate_time h
  bool_and' ((Flat.legal_time e).comp hc) (decide_eq' ((Flat.write_time e c h.put).comp hc) id')

theorem parse_time (h : Fast r e) :
    ComputableInPolyTime (parse r) encBits (encSilentOption (Flat.encData e)) :=
  ite' (valid_time h) ((optionSome _).comp (candidate_time h)) (const none)

theorem finite_parse_time [Fintype K] [Zero K] (reader : Reader c) :
    ComputableInPolyTime (parse (finite reader)) encBits
      (encSilentOption (Flat.encData (encFinite K))) :=
  parse_time (finite_fast reader)

theorem rational_parse_time :
    ComputableInPolyTime (parse rational) encBits (encSilentOption (Flat.encData encRat)) :=
  parse_time rational_fast

end TTOrder.Parsing
