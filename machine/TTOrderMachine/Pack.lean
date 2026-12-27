module

public import TTOrderMachine.Header
public import TTOrder.Cost.Fixed.Codec.Pack
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Finite
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat

/-! The finite letter table emits three kinds of words. Position zero
uses the first word even for a singleton input. The length bound needs
only the dimension fields and applies also to the empty list. -/

@[expose] public section
namespace TTOrder.Fixed

open Cslib.Encoding Turing.MultiTapeTM ComputableInPolyTime

variable {K : Type} [Field K] {D W : ℕ} [NeZero W]

private theorem word_time {A : Type} [Finite A] [Inhabited A]
    (enc : A ↪ List Bool) (first last body : A → List Bool) :
    ComputableInPolyTime (fun p : List A × ℕ =>
      let f := p.1.getD p.2 default
      if p.2 = 0 then first f else if p.2+1 = p.1.length then last f else body f)
      (encProd (encList enc) encUnary) encBits := by
  have hl : ComputableInPolyTime (@List.length A) (encList enc) encUnary := length enc
  have h₁ := fst (encList enc) encUnary
  have h₂ := snd (encList enc) encUnary
  have hf := listGetDWithInput h₁ h₂ default
  have emit (f : A → List Bool) :
      ComputableInPolyTime (fun p : List A × ℕ => f (p.1.getD p.2 default))
        (encProd (encList enc) encUnary) encBits := (of_finite f).comp hf
  simpa only [beq_iff_eq,Function.comp_apply] using
    ite' (unary_beq h₂ (const 0)) (emit first)
      (ite' (unary_beq (unary_add' h₂ (const 1)) (hl.comp h₁)) (emit last) (emit body))

theorem pack_time (c : Encoding.Code K) :
    ComputableInPolyTime (pack (D := D) (W := W) c)
      (encList (encFinite (Letter D W))) encBits := by
  let enc := encFinite (Letter D W)
  have hl : ComputableInPolyTime (@List.length (Letter D W)) (encList enc) encUnary := length enc
  have hh := bitsAppend (bitsAppend (ThreePartitionCompat.natCode_time.comp hl)
    (bitsFlatten (replicate hl (const (Encoding.natCode D)))))
    (bitsFlatten (replicate (unary_sub' hl (const 1)) (const (Encoding.natCode W))))
  let f := fun (u : List (Letter D W)) (i : ℕ) =>
    let a := u.getD i default
    if i = 0 then firstBits c a else if i+1 = u.length then lastBits c a else bodyBits c a
  exact bitsAppend hh (flatMapToBitsWithInput (f := f)
    (unary_range' hl) (word_time enc (firstBits c) (lastBits c) (bodyBits c)))

theorem length_le_pack (c : Encoding.Code K) (u : List (Letter D W)) :
    u.length ≤ (pack c u).length := by
  have h : u.length ≤ (List.replicate u.length (Encoding.natCode D)).flatten.length := by
    rw [List.length_flatten,List.map_replicate,List.sum_replicate,smul_eq_mul]
    exact Nat.le_mul_of_pos_right _ (Encoding.natCode_pos _)
  simp only [pack,List.length_append]
  omega

end TTOrder.Fixed
