module

public import TTOrder.Cost.Fixed.Order
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Finite
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain

/-! In the witness, letters are numbered once for fixed physical dimension
and width. Positions in the proposed order are unsigned unary integers. -/

@[expose] public section
namespace TTOrder.Fixed

open Cslib.Encoding Turing.MultiTapeTM ComputableInPolyTime

abbrev Witness (D W : ℕ) := List (Letter D W) × List ℕ

noncomputable abbrev encWitness (D W : ℕ) : Witness D W ↪ List Bool :=
  encProd (encList (encFinite (Letter D W))) (encList encUnary)

section Table

variable {A : Type} (enc : A ↪ List Bool) (fallback : A)

/-- A decoder for any fixed finite alphabet. The table is fixed in the machine. -/
def lookup : List A → List Bool → A
  | [],_ => fallback
  | a :: l,s => if decide (s = enc a) then a else lookup l s

theorem lookup_eq {l : List A} {a : A} (h : a ∈ l) :
    lookup enc fallback l (enc a) = a := by
  induction l with
  | nil => contradiction
  | cons b l ih =>
    simp only [lookup,decide_eq_true_eq]
    split
    · rename_i he
      exact (enc.injective he).symm
    · rename_i hn
      exact ih ((List.mem_cons.mp h).resolve_left (mt (congrArg enc) hn))

theorem lookup_time (l : List A) :
    ComputableInPolyTime (lookup enc fallback l) encBits enc := by
  induction l with
  | nil => exact const _
  | cons a l ih =>
    exact ite' (decide_eq' id' (const (enc a))) (const a) ih

noncomputable def alphabetDecoder [Fintype A] : Decoder enc where
  decode := lookup enc fallback Finset.univ.toList
  decode_enc _ := lookup_eq enc fallback (by simp)
  computable := (lookup_time enc fallback _).exists_degree

end Table

noncomputable def witnessDecoder (D W : ℕ) : Decoder (encWitness D W) :=
  Decoder.pair (Decoder.list (alphabetDecoder _ default)) (Decoder.list Decoder.unary)

variable {D W : ℕ}

/-- The set of reachable boards has a fixed finite encoding. Its length
is bounded at every iteration, irrespective of the number of axes. -/
theorem test_time (K : Type) [Field K] (k : ℕ) [NeZero W] :
    ComputableInPolyTime (test (D := D) (W := W) K k)
      (encList (encProd (encFinite (Letter D W)) encBool)) encBool := by
  have hfold : ComputableInPolyTime
      (fun u : List (Letter D W × Bool) => u.foldl step (initial k W))
      (encList (encProd (encFinite (Letter D W)) encBool)) (encFinite (States k W)) := by
    refine foldl_of_bounded_growth (step := step)
      (encA := encProd (encFinite (Letter D W)) encBool)
      (growth := Nat.card (States k W)) id' (const (initial k W)) (of_finite _) ?_
    intro state letter
    exact (length_encFinite_lt _).le.trans (Nat.le_add_left _ _)
  exact (of_finite (finalCheck K k)).comp hfold

theorem mark_time :
    ComputableInPolyTime (fun z : Witness D W => mark z.1 z.2) (encWitness D W)
      (encList (encProd (encFinite (Letter D W)) encBool)) := by
  have hm : ComputableInPolyTime (fun z : Witness D W => List.range z.1.length)
      (encWitness D W) (encList encUnary) :=
    range.comp ((length_list _).comp (fst' id'))
  exact mapWithInput (f := fun z i => (z.1.getD i default,decide (i ∈ z.2))) hm
    ((listGetDWithInput (fst' (fst' id')) (snd' id') default).prod
      (decide_mem (snd' (fst' id')) (snd' id')))

theorem valid_time :
    ComputableInPolyTime (fun p : ℕ × List ℕ => valid p.1 p.2)
      (encProd encUnary (encList encUnary)) encBool := by
  exact bool_and' (decide_eq' ((length_list encUnary).comp (snd' id')) (fst' id'))
    (allWithInput (test := fun p i => decide (i ∈ p.2)) (range.comp (fst' id'))
      (decide_mem (snd' (fst' id')) (snd' id')))

private noncomputable def prefixCheck (K : Type) [Field K] (b : ℕ) [NeZero W]
    (z : Witness D W) (t : ℕ) :=
  !(test K (b+1) (mark z.1 (z.2.take t)))

private theorem prefix_time (K : Type) [Field K] (b : ℕ) [NeZero W] :
    ComputableInPolyTime (fun p : Witness D W × ℕ => prefixCheck K b p.1 p.2)
      (encProd (encWitness D W) encUnary) encBool := by
  have htest := (test_time (W := W) (D := D) K (b+1)).comp mark_time
  have hl := fst (encWitness D W) encUnary
  have hr := snd (encWitness D W) encUnary
  have htake := listTakeWithInput (snd' hl) hr
  exact bool_not.comp (htest.comp ((fst' hl).prod htake))

private theorem prefixes_time (K : Type) [Field K] (b : ℕ) [NeZero W] :
    ComputableInPolyTime (fun z : Witness D W =>
      (List.range (z.1.length+1)).all (prefixCheck K b z))
      (encWitness D W) encBool := by
  have hl : ComputableInPolyTime (fun z : Witness D W => z.1.length)
      (encWitness D W) encUnary := (length_list _).comp (fst' id')
  exact allWithInput (test := prefixCheck K b)
    (range.comp (unary_succ.comp hl)) (prefix_time K b)

theorem eligible_time (K : Type) [Field K] (b : ℕ) [NeZero W] :
    ComputableInPolyTime (fun z : Witness D W => eligible K b z.1 z.2)
      (encWitness D W) encBool := by
  have hu := fst (encList (encFinite (Letter D W))) (encList encUnary)
  have hv := snd (encList (encFinite (Letter D W))) (encList encUnary)
  have hl := (length_list _).comp hu
  have ht := (test_time (D := D) (W := W) K (b+1)).comp mark_time
  have hfirst := ht.comp (hu.prod (const (List.range 14)))
  have hvalid := valid_time.comp (hl.prod hv)
  have hall := prefixes_time (W := W) (D := D) K b
  exact bool_and' (bool_and' (bool_and' (unary_lt' (const 14) hl) hfirst) hvalid) hall

end TTOrder.Fixed
