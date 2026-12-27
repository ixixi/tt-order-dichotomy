module
public import TTOrderMachine.Verify
public import TTOrderMachine.Header
public import TTOrder.Cost.Flat.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain

/-! The witness stores three unary dimensions and the coefficient list of each
core. The verifier checks the adjacent widths and writes the input format,
which omits the two outer bonds and each repeated inner bond. -/

@[expose] public section
namespace TTOrder.Flat

open Cslib.Encoding Turing.MultiTapeTM ComputableInPolyTime
open ThreePartitionCompat (natCode_time)

variable {K : Type}

abbrev encBlock (enc : K ↪ List Bool) : Block K ↪ List Bool :=
  encProd encUnary (encProd encUnary (encProd encUnary (encList enc)))

abbrev encData (enc : K ↪ List Bool) : Data K ↪ List Bool :=
  encList (encBlock enc)

def dataDecoder {enc : K ↪ List Bool} (D : Decoder enc) : Decoder (encData enc) :=
  Decoder.list (Decoder.pair Decoder.unary
    (Decoder.pair Decoder.unary (Decoder.pair Decoder.unary (Decoder.list D))))

variable (enc : K ↪ List Bool)

theorem sane_time : ComputableInPolyTime sane (encBlock enc) encBool := by
  have ha : ComputableInPolyTime (fun a : Block K => a) (encBlock enc) (encBlock enc) := id'
  have hm := fst' ha
  have hp := fst' (snd' ha)
  have hq := fst' (snd' (snd' ha))
  have hl := (length_list enc).comp (snd' (snd' (snd' ha)))
  exact bool_and' (bool_and' (bool_and' (unary_lt' (const 0) hm)
    (unary_lt' (const 0) hp)) (unary_lt' (const 0) hq))
    (decide_eq' hl (unary_mul' (unary_mul' hm hp) hq))

private theorem rights_time :
    ComputableInPolyTime (fun u : Data K => u.map (fun a => a.2.2.1))
      (encData enc) (encList encUnary) :=
  mapWithInput (encA := encBlock enc) (f := fun _ (a : Block K) => a.2.2.1) id' (fst' (snd' (snd' (snd' id'))))

theorem legal_time : ComputableInPolyTime legal (encData enc) encBool := by
  have hl : ComputableInPolyTime (fun u : Data K => u.map (fun a => a.2.1))
      (encData enc) (encList encUnary) :=
    mapWithInput (encA := encBlock enc) (f := fun _ (a : Block K) => a.2.1) id' (fst' (snd' (snd' id')))
  have hs : ComputableInPolyTime (fun u : Data K => u.all sane) (encData enc) encBool :=
    allWithInput (encA := encBlock enc) (test := fun _ (a : Block K) => sane a) id' ((sane_time enc).comp (snd' id'))
  have hp := (listAppend encUnary).comp (hl.prod (const [1]))
  have hq := (listAppend encUnary).comp ((const [1]).prod (rights_time enc))
  exact bool_and' (bool_and' (unary_lt' (const 0) (length_list (encBlock enc))) hs)
    (decide_eq' hp hq)

private theorem widths_time :
    ComputableInPolyTime (fun u : Data K =>
        (u.map (fun a => a.2.2.1)).dropLast.flatMap Encoding.natCode)
      (encData enc) encBits := by
  have hr := rights_time enc
  have ht := listTakeWithInput hr (unary_sub' ((length_list _).comp hr) (const 1))
  simp only [List.dropLast_eq_take]
  exact flatMapToBitsWithInput (f := fun _ i => Encoding.natCode i) ht
    (natCode_time.comp (snd' id'))

theorem write_time (c : Encoding.Code K) (h : ComputableInPolyTime c.put enc encBits) :
    ComputableInPolyTime (write c) (encData enc) encBits := by
  have hd := natCode_time.comp (length_list (encBlock enc))
  have hm : ComputableInPolyTime
      (fun u : Data K => u.flatMap (fun a => Encoding.natCode a.1)) (encData enc) encBits :=
    flatMapToBitsWithInput (enc := encBlock enc) (f := fun _ (a : Block K) => Encoding.natCode a.1) id'
      (natCode_time.comp (fst' (snd' id')))
  have he : ComputableInPolyTime (fun a : Block K => a.2.2.2.flatMap c.put)
      (encBlock enc) encBits :=
    flatMapToBitsWithInput (enc := enc) (f := fun _ z => c.put z) (snd' (snd' (snd' id')))
      (h.comp (snd' id'))
  exact bitsAppend (bitsAppend (bitsAppend hd hm) (widths_time enc))
    (flatMapToBitsWithInput (enc := encBlock enc) (f := fun _ (a : Block K) => a.2.2.2.flatMap c.put) id'
      (he.comp (snd' id')))

private theorem entries_bound (c : Encoding.Code K) (k : ℕ)
    (h : ∀ a, (enc a).length ≤ k * (c.put a).length) (l : List K) :
    (encList enc l).length ≤ (2*k+1) * (l.flatMap c.put).length := by
  have hs : (l.map (fun a => (enc a).length)).sum ≤ k * (l.flatMap c.put).length := by
    induction l with
    | nil => simp
    | cons a l ih =>
      rw [List.map_cons,List.sum_cons,List.flatMap_cons,List.length_append,Nat.mul_add]
      exact Nat.add_le_add (h a) ih
  rw [Cslib.Encoding.length_encList,Nat.add_mul,Nat.one_mul,Nat.mul_assoc]
  exact Nat.add_le_add (Nat.mul_le_mul_left 2 hs) (Encoding.word_count c.pos l)

/-- Positivity makes all three unary dimensions cheap compared with the
coefficient words, even for a core with just one entry. -/
private theorem block_bound (c : Encoding.Code K) (k : ℕ)
    (h : ∀ a, (enc a).length ≤ k * (c.put a).length) (a : Block K)
    (ha : sane a = true) :
    2 * (encBlock enc a).length + 1 ≤ (21+4*k) * (a.2.2.2.flatMap c.put).length := by
  rcases a with ⟨m,p,q,l⟩
  simp only [sane,Bool.and_eq_true,decide_eq_true_eq] at ha
  obtain ⟨⟨⟨hm,hp⟩,hq⟩,hl⟩ := ha
  have hs : m*p*q ≤ (l.flatMap c.put).length := hl ▸ Encoding.word_count c.pos l
  have hm' := (Nat.le_mul_of_pos_right m hp).trans ((Nat.le_mul_of_pos_right _ hq).trans hs)
  have hp' := (Nat.le_mul_of_pos_left p hm).trans ((Nat.le_mul_of_pos_right _ hq).trans hs)
  have hq' := (Nat.le_mul_of_pos_left q (Nat.mul_pos hm hp)).trans hs
  have he := entries_bound enc c k h l
  simp only [encBlock,length_encProd,encUnary_apply,List.length_replicate,Nat.add_mul,
    Nat.one_mul,Nat.mul_assoc] at he ⊢
  omega

private theorem payload_bound (c : Encoding.Code K) (k : ℕ)
    (h : ∀ a, (enc a).length ≤ k * (c.put a).length) (u : Data K)
    (hu : u.all sane = true) :
    (encData enc u).length ≤ (21+4*k) * (u.flatMap (fun a => a.2.2.2.flatMap c.put)).length := by
  induction u with
  | nil => simp [encData]
  | cons a u ih =>
    rw [List.all_cons,Bool.and_eq_true] at hu
    obtain ⟨ha,hu⟩ := hu
    have ht := Nat.add_le_add (block_bound enc c k h a ha) (ih hu)
    rw [List.flatMap_cons,List.length_append,Nat.mul_add]
    simpa only [encData,Turing.MultiTapeTM.length_encList,List.map_cons,List.sum_cons] using ht

theorem length_bound (c : Encoding.Code K) (k : ℕ)
    (h : ∀ a, (enc a).length ≤ k * (c.put a).length) (u : Data K)
    (hu : legal u = true) :
    (encData enc u).length ≤ (21+4*k) * (write c u).length := by
  simp only [legal,Bool.and_eq_true] at hu
  rw [write,List.length_append]
  exact (payload_bound enc c k h u hu.1.2).trans
    (Nat.mul_le_mul_left _ (Nat.le_add_left _ _))

noncomputable def finiteDecoder (K : Type) [Fintype K] [Zero K] :
    Decoder (encData (encFinite K)) :=
  dataDecoder (Fixed.alphabetDecoder _ 0)

theorem finite_write_time [Finite K] (c : Encoding.Code K) :
    ComputableInPolyTime (write c) (encData (encFinite K)) encBits :=
  write_time _ c (of_finite c.put)

theorem finite_length_bound [Finite K] (c : Encoding.Code K) (u : Data K)
    (hu : legal u = true) :
    (encData (encFinite K) u).length ≤ (21+4*Nat.card K) * (write c u).length :=
  length_bound _ c _ (fun a => (length_encFinite_lt a).le.trans
    (Nat.le_mul_of_pos_right _ (c.pos a))) u hu

end TTOrder.Flat
