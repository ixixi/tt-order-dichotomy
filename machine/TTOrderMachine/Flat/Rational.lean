module

public import TTOrderMachine.Flat
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Rat.Sum
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString

/-! The rational witness uses the machine library's signed binary numerator
and positive binary denominator. The input frames both magnitudes after
incrementing them. All conversions below operate directly on binary data. -/

@[expose] public section
namespace TTOrder.Flat

open Cslib.Encoding Turing.MultiTapeTM ComputableInPolyTime

def rationalDecoder : Decoder (encData encRat) :=
  dataDecoder Decoder.rat

theorem binary_natCode_time : ComputableInPolyTime Encoding.natCode encNat encBits :=
  ThreePartitionCompat.frame_time.comp (natBits.comp (binary_add' id' (const 1)))

theorem rational_put_time :
    ComputableInPolyTime Encoding.rationals.put encRat encBits :=
  bitsCons (intBin_isNeg.comp rat_num)
    (bitsAppend (binary_natCode_time.comp (intBin_natAbs.comp rat_num))
      (binary_natCode_time.comp rat_den))

theorem rational_write_time :
    ComputableInPolyTime (write Encoding.rationals) (encData encRat) encBits :=
  write_time _ _ rational_put_time

theorem encRat_le_word (q : ℚ) :
    (encRat q).length ≤ (Encoding.rationals.put q).length := by
  rw [length_encRat,Encoding.rational_length,Nat.size_eq_bits_len,Nat.size_eq_bits_len]
  have := Nat.size_le_size (Nat.le_add_right q.num.natAbs 1)
  have := Nat.size_le_size (Nat.le_add_right q.den 1)
  omega

/-- The additive bit is needed at zero. -/
theorem word_le_twice_encRat_add_one (q : ℚ) :
    (Encoding.rationals.put q).length ≤ 2 * (encRat q).length + 1 := by
  have hs (n : ℕ) : (n+1).size ≤ n.size + 1 := by
    rw [Nat.size_le,Nat.pow_succ]
    have := Nat.lt_size_self n
    omega
  rw [length_encRat,Encoding.rational_length,Nat.size_eq_bits_len,Nat.size_eq_bits_len]
  have := hs q.num.natAbs
  have := hs q.den
  omega

theorem rational_length_bound (u : Data ℚ) (hu : legal u = true) :
    (encData encRat u).length ≤ 25 * (write Encoding.rationals u).length :=
  length_bound _ _ 1 (fun q => by rw [Nat.one_mul]; exact encRat_le_word q) u hu

end TTOrder.Flat
