module

public import TTOrderMachine.Flat.Rational
public import TTOrder.Cost.Flat.Decode
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain

/-! A total head and remainder on bit strings. On codewords these
operations must invert concatenation. On malformed strings the only
requirement is that the remainder does not grow. -/

@[expose] public section
namespace TTOrder.Parsing

open Encoding Cslib.Encoding Turing.MultiTapeTM ComputableInPolyTime

variable {K X : Type} {c : Code K} {e : K ↪ Bits} {d : X ↪ Bits}

structure Letter (c : Code K) where
  get : Bits → K
  rest : Bits → Bits
  head : ∀ x s, get (c.put x ++ s) = x
  tail : ∀ x s, rest (c.put x ++ s) = s
  shrinks : ∀ s, (rest s).length ≤ s.length

structure Fast (r : Letter c) (e : K ↪ Bits) : Prop where
  get : ComputableInPolyTime r.get encBits e
  rest : ComputableInPolyTime r.rest encBits encBits
  put : ComputableInPolyTime c.put e encBits

namespace Letter

variable (r : Letter c)

def many (n : ℕ) (s : Bits) : List K :=
  (List.range n).map fun i => r.get (r.rest^[i] s)

theorem after_words (l : List K) (s : Bits) :
    r.rest^[l.length] (l.flatMap c.put ++ s) = s := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.length_cons,Function.iterate_succ_apply,List.flatMap_cons,List.append_assoc,r.tail,ih]

theorem many_words (l : List K) (s : Bits) :
    r.many l.length (l.flatMap c.put ++ s) = l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [many,List.length_cons,List.range_succ_eq_map,List.map_cons,List.map_map,
      List.flatMap_cons,List.append_assoc,Function.iterate_zero_apply,r.head]
    simp only [Function.comp_def,Function.iterate_succ_apply,r.tail]
    exact congrArg (a :: ·) ih

end Letter

variable {r : Letter c} {k : X → ℕ} {s : X → Bits}

theorem Fast.skip (hr : Fast r e)
    (hk : ComputableInPolyTime k d encUnary) (hs : ComputableInPolyTime s d encBits) :
    ComputableInPolyTime (fun p => r.rest^[k p] (s p)) d encBits :=
  iterate_of_bounded_growth (growth := 0) hk hs hr.rest (fun w => r.shrinks w)

theorem Fast.many (hr : Fast r e)
    (hk : ComputableInPolyTime k d encUnary) (hs : ComputableInPolyTime s d encBits) :
    ComputableInPolyTime (fun p => r.many (k p) (s p)) d (encList e) :=
  mapWithInput (f := fun p i => r.get (r.rest^[i] (s p))) (range.comp hk)
    (hr.get.comp (hr.skip (snd d encUnary) (hs.comp (fst d encUnary))))

def wordLen (s : Bits) : ℕ := s.idxOf false

def payload (s : Bits) := s.drop (wordLen s + 1)

def unframe (s : Bits) : Bits := (payload s).take (wordLen s)

def remaining (s : Bits) : Bits := (payload s).drop (wordLen s)

private theorem wordLen_prefix (n : ℕ) (s : Bits) :
    wordLen (List.replicate n true ++ false :: s) = n := by
  unfold wordLen
  induction n with
  | zero => simp
  | succ n ih => simp [List.replicate_succ,ih]

private theorem framed_size (w s : Bits) : wordLen (frame w ++ s) = w.length := by
  simp only [frame,List.append_assoc,List.cons_append,wordLen_prefix]

private theorem payload_frame (w s : Bits) : payload (frame w ++ s) = w ++ s := by
  rw [payload,framed_size]
  have he : w.length+1 = (List.replicate w.length true ++ [false]).length := by simp
  rw [he]
  change List.drop _ ((List.replicate w.length true ++ false :: w) ++ s) = _
  simpa only [List.append_assoc,List.cons_append,List.nil_append] using
    (List.drop_left (l₁ := List.replicate w.length true ++ [false]) (l₂ := w ++ s))

def natural : Letter naturals where
  get s := Decoder.nat.decode (unframe s) - 1
  rest := remaining
  head n s := by
    change Decoder.nat.decode (unframe (frame (n+1).bits ++ s)) - 1 = n
    rw [unframe,payload_frame,framed_size,List.take_left]
    change Decoder.nat.decode (encNat (n+1)) - 1 = n
    rw [Decoder.nat.decode_enc,Nat.add_sub_cancel]
  tail n s := by
    change remaining (frame (n+1).bits ++ s) = s
    rw [remaining,payload_frame,framed_size,List.drop_left]
  shrinks s := by
    simp only [remaining,payload,List.length_drop]
    omega

theorem natural_fast : Fast natural encNat := by
  have hn : ComputableInPolyTime wordLen encBits encUnary := idxOfWithInput bitsToList (const false)
  have hp : ComputableInPolyTime payload encBits encBits :=
    bitsDropWithInput id' (unary_succ.comp hn)
  exact ⟨binary_sub' (Decoder.nat.computableInPolyTime.comp (bitsTakeWithInput hp hn)) (const 1),
    bitsDropWithInput hp hn, Flat.binary_natCode_time⟩

end TTOrder.Parsing
