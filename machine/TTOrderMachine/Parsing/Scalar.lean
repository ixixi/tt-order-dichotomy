module

public import TTOrderMachine.Parsing.Word
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary

/-! Coefficients can be decoded independently of the tensor dimensions.
Rational words are converted to binary integer pairs. Over a fixed
finite field the prefix table works for every code admitting a reader. -/

@[expose] public section
namespace TTOrder.Parsing

open Encoding Cslib.Encoding Turing.MultiTapeTM ComputableInPolyTime

variable {K X : Type} {c : Code K} {e : K ↪ Bits} {d : X ↪ Bits}

def ratPair (s : Bits) : ℤ × ℕ :=
  let t := s.drop 1
  (signed (s.getD 0 false) (natural.get t), natural.get (natural.rest t))

theorem ratPair_word (x : ℚ) (s : Bits) :
    ratPair (rationals.put x ++ s) = (x.num,x.den) := by
  change ratPair ((decide (x.num < 0) ::
    (naturals.put x.num.natAbs ++ naturals.put x.den)) ++ s) = _
  simp only [ratPair,List.cons_append,List.append_assoc,List.getD_cons_zero,List.drop_succ_cons,
    List.drop_zero,natural.head,natural.tail,signed_abs]

def rational : Letter rationals where
  get s := Decoder.rat.decode (encRatData (ratPair s))
  rest s := natural.rest (natural.rest (s.drop 1))
  head x s := by
    rw [ratPair_word,← encRat_apply,Decoder.rat.decode_enc]
  tail x s := by
    change natural.rest (natural.rest (((decide (x.num < 0) ::
      (naturals.put x.num.natAbs ++ naturals.put x.den)) ++ s).drop 1)) = s
    simp only [List.cons_append,List.append_assoc,List.drop_succ_cons,List.drop_zero,natural.tail]
  shrinks s := by
    apply (natural.shrinks _).trans
    apply (natural.shrinks _).trans
    rw [List.length_drop]
    exact Nat.sub_le _ _

theorem rational_fast : Fast rational encRat := by
  have ht : ComputableInPolyTime (fun s : Bits => s.drop 1) encBits encBits :=
    bitsDropWithInput id' (const 1)
  have hb : ComputableInPolyTime (fun s : Bits => s.getD 0 false) encBits encBool :=
    bitsGetDWithInput id' (const 0) false
  have hr := natural_fast.rest.comp ht
  have hp : ComputableInPolyTime ratPair encBits encRatData :=
    (intBin_signMagnitude.comp (hb.prod (natural_fast.get.comp ht))).prod (natural_fast.get.comp hr)
  have hw : ComputableInPolyTime (fun z => encRatData z) encRatData encBits := of_eq fun _ => rfl
  exact ⟨Decoder.rat.computableInPolyTime.comp (hw.comp hp),
    natural_fast.rest.comp hr, Flat.rational_put_time⟩

section Finite

variable [Zero K]

def search (c : Code K) : List K → Bits → K
  | [], _ => 0
  | a :: l, s => if decide (s.take (c.put a).length = c.put a) then a else search c l s

theorem search_word (r : Reader c) (x : K) (s : Bits) (l : List K) (h : x ∈ l) :
    search c l (c.put x ++ s) = x := by
  induction l with
  | nil => contradiction
  | cons a l ih =>
    rw [search]
    split
    · rename_i he
      have hh := List.take_append_drop (c.put a).length (c.put x ++ s)
      rw [of_decide_eq_true he] at hh
      have hg := congrArg r.get hh
      rw [r.restores,r.restores] at hg
      exact congrArg Prod.fst (Option.some.inj hg)
    · rename_i hn
      apply ih
      exact (List.mem_cons.mp h).resolve_left (by rintro rfl; simp at hn)

variable [Fintype K]

noncomputable def finite (r : Reader c) : Letter c where
  get := search c Finset.univ.toList
  rest s := s.drop (c.put (search c Finset.univ.toList s)).length
  head x s := search_word r x s _ (by simp)
  tail x s := by
    rw [search_word r x s _ (by simp),List.drop_left]
  shrinks s := by
    rw [List.length_drop]
    exact Nat.sub_le _ _

theorem search_time (c : Code K) (l : List K) :
    ComputableInPolyTime (search c l) encBits (encFinite K) := by
  induction l with
  | nil => exact const 0
  | cons a l ih =>
    have ht : ComputableInPolyTime (fun s : Bits => s.take (c.put a).length) encBits encBits :=
      bitsTakeWithInput id' (const _)
    exact ite' (decide_eq' ht (const (c.put a))) (const a) ih

theorem finite_fast (r : Reader c) : Fast (finite r) (encFinite K) := by
  have hx := search_time c Finset.univ.toList
  have hn : ComputableInPolyTime (fun x => (c.put x).length) (encFinite K) encUnary :=
    of_finite _
  exact ⟨hx,bitsDropWithInput id' (hn.comp hx),of_finite _⟩

end Finite

end TTOrder.Parsing
