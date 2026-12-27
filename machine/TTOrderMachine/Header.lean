module

public import TTOrderMachine.Unary
public import TTOrder.Cost.Encoding.Bits
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString

/-! Write the canonical shape prefix of the padded six-state train.
The number of internal axes is supplied in unary. -/

@[expose] public section
namespace TTOrder.ThreePartitionCompat

open Cslib.Encoding Turing.MultiTapeTM ComputableInPolyTime

theorem frame_time : ComputableInPolyTime Encoding.frame encBits encBits :=
  bitsAppend ((bitsReplicate true).comp length_bits) (bitsCons (const false) id')

theorem natCode_time : ComputableInPolyTime Encoding.natCode encUnary encBits :=
  frame_time.comp (natBits.comp (unary_to_binary.comp unary_succ))

/-- With n interior cores, the header contains n+2 physical dimensions
and n+1 internal bond dimensions. The two unit outer bonds are implicit. -/
def header (t n : ℕ) : List Bool :=
  Encoding.natCode (n+2) ++
    (List.replicate (n+2) (Encoding.natCode (2+t))).flatten ++
    (List.replicate (n+1) (Encoding.natCode (6+t))).flatten

theorem header_time (t : ℕ) :
    ComputableInPolyTime (header t) encUnary encBits := by
  have h2 : ComputableInPolyTime (fun n : ℕ => n+2) encUnary encUnary :=
    unary_succ.comp unary_succ
  have h1 : ComputableInPolyTime (fun n : ℕ => n+1) encUnary encUnary :=
    unary_succ
  exact bitsAppend (bitsAppend (natCode_time.comp h2)
    (bitsFlatten (replicate h2 (const (Encoding.natCode (2+t))))))
    (bitsFlatten (replicate h1 (const (Encoding.natCode (6+t)))))

end TTOrder.ThreePartitionCompat
