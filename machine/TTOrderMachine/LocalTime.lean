module

public import TTOrderMachine.LocalTime.Transition
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership

/-! A complete time bound for the Boolean verifier on arbitrary bit strings
and certificate tables. The input comparison uses the original TT encoding.
All tuple lengths and the permutation alphabet depend only on j. -/

@[expose] public section
namespace TTOrder.Local

open Cslib.Encoding Turing.MultiTapeTM ComputableInPolyTime

variable {K X : Type} [Field K] {j : ℕ}
  {d : X ↪ List Bool} {e : K ↪ List Bool}
variable [DecidableEq K]

theorem sweep_time (op : Operations e) {u : X → Flat.Data K} {s : X → List ℕ}
    {t : X → List (Raw K j)}
    (hu : ComputableInPolyTime u d (Flat.encData e)) (hs : ComputableInPolyTime s d (encList encUnary))
    (ht : ComputableInPolyTime t d (encList (encRaw e j))) :
    ComputableInPolyTime (fun p => sweep (u p) (s p) (t p)) d encBool := by
  have hlen := (length_list (Flat.encBlock e)).comp hu
  have hcount := decide_eq' ((length_list (encRaw e j)).comp ht) (unary_succ.comp hlen)
  have hi := initial_time op (listGetDWithInput ht (const 0) default)
  have hf := terminal_time (listGetDWithInput ht hlen default)
  have hp := fst d encUnary
  have hk := snd d encUnary
  have hA := listGetDWithInput (ht.comp hp) hk default
  have hB := listGetDWithInput (ht.comp hp) (unary_succ.comp hk) default
  have hg := listGetDWithInput (hu.comp hp) hk default
  have hl := decide_mem (hs.comp hp) hk
  exact bool_and' (bool_and' (bool_and' hcount hi) hf)
    (allWithInput (test := fun p i => transition ((t p).getD i default)
      ((t p).getD (i+1) default) ((u p).getD i default) (decide (i ∈ s p)))
      (range.comp hlen) (transition_time op hA hB hg hl))

theorem check_time (c : Encoding.Code K) (j : ℕ) (op : Operations e)
    (hw : ComputableInPolyTime c.put e encBits) :
    ComputableInPolyTime (fun p : Encoding.Bits × Cert K j => check c j p.1 p.2)
      (encProd encBits (encCert e j)) encBool := by
  let input := encProd encBits (encCert e j)
  have hz := snd encBits (encCert e j)
  have hu := fst' hz
  have hp := fst' (snd' hz)
  have ht := snd' (snd' hz)
  have hlen := (length_list (Flat.encBlock e)).comp hu
  have ha := (Flat.legal_time e).comp hu
  have hb := decide_eq' ((Flat.write_time e c hw).comp hu) (fst encBits (encCert e j))
  have hc := Fixed.valid_time.comp (hlen.prod hp)
  have hd := decide_eq' ((length_list (encList (encRaw e j))).comp ht) (unary_succ.comp hlen)
  have hq := fst input encUnary
  have hi := snd input encUnary
  have hs := listTakeWithInput (hp.comp hq) hi
  have hf := listGetDWithInput (ht.comp hq) hi []
  have hsw := sweep_time op (hu.comp hq) hs hf
  have hall := allWithInput (encIn := input) (encA := encUnary)
    (test := fun (p : Encoding.Bits × Cert K j) (i : ℕ) =>
      sweep p.2.1 (p.2.2.1.take i) (p.2.2.2.getD i []))
    (range.comp (unary_succ.comp hlen)) hsw
  exact bool_and' (bool_and' (bool_and' (bool_and' ha hb) hc) hd) hall

theorem finite_check_time [Finite K] (c : Encoding.Code K) (j : ℕ) :
    ComputableInPolyTime (fun p : Encoding.Bits × Cert K j => check c j p.1 p.2)
      (encProd encBits (encCert (encFinite K) j)) encBool :=
  check_time c j (finite_operations K) (of_finite c.put)

theorem rational_check_time (j : ℕ) :
    ComputableInPolyTime (fun p : Encoding.Bits × Cert ℚ j => check Encoding.rationals j p.1 p.2)
      (encProd encBits (encCert encRat j)) encBool :=
  check_time _ j rational_operations Flat.rational_put_time

noncomputable def finite_decoder (K : Type) [Fintype K] [Zero K] (j : ℕ) :
    Decoder (encCert (encFinite K) j) :=
  certDecoder (Fixed.alphabetDecoder _ 0) j

noncomputable def rational_decoder (j : ℕ) : Decoder (encCert encRat j) :=
  certDecoder Decoder.rat j

end TTOrder.Local
