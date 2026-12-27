module

public import TTOrderMachine.Unary
import CslibFrontier.Tactic.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary

/-! The input to the path construction is a valid record even on
malformed strings. Test the data before generating any axes. -/

@[expose] public section
namespace TTOrder.ThreePartitionCompat

open Cslib.Complexity Cslib.Encoding Turing.MultiTapeTM ComputableInPolyTime

def good (x : ThreePartitionInstance) : Bool :=
  decide (0 < x.numGroups) &&
  decide (x.numbers.length = 3 * x.numGroups) &&
  decide (x.numbers.sum = x.numGroups * x.target) &&
  (x.numbers.all fun a => decide (x.target < 4*a) && decide (2*a < x.target))

theorem good_iff (x : ThreePartitionInstance) : good x = true ↔ x.Valid := by
  simp only [good,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,and_assoc]
  exact ⟨fun ⟨a,b,c,d⟩ => ⟨a,b,c,d⟩,fun ⟨a,b,c,d⟩ => ⟨a,b,c,d⟩⟩

theorem good_time : ComputableInPolyTime good encThreePartitionUnary encBool := by
  have g : ComputableInPolyTime good encThreePartition encBool := by polytime [good]
  have ns : ComputableInPolyTime (fun x : ThreePartitionInstance => x.numbers)
      encThreePartitionUnary (encList encNat) := by
    simpa only [Function.comp_def, List.map_id'] using
      (ComputableInPolyTime.map unary_to_binary).comp
        (encThreePartitionUnary_numbers_polyTime id')
  have text : ComputableInPolyTime (fun x => x) encThreePartitionUnary encThreePartition :=
    encThreePartition_mk_polyTime ns (by polytime) (by polytime)
  exact g.comp text

def normalize (s : List Bool) : ThreePartitionInstance :=
  if good (receive s) then receive s else asFrontier fixedNo

theorem normalize_time : ComputableInPolyTime normalize encBits encThreePartitionUnary := by
  have hv : ComputableInPolyTime (fun s => good (receive s)) encBits encBool :=
    good_time.comp receive_time
  have hx := receive_time
  polytime [normalize]

theorem receive_encode (I : Instance) : receive (Unary.encode I) = asFrontier I := by
  simp [receive,Unary.encode,asFrontier]

theorem receive_valid {s : List Bool} (h : (receive s).Valid) :
    ∃ I, Valid3P I ∧ Unary.encode I = s := by
  have he : Unary.fields ((receive s).target :: (receive s).numbers) = s := by
    have ne := h.1
    unfold receive at ne ⊢
    split
    · rename_i hs
      cases e : read s with
      | nil => simp [e] at ne
      | cons a xs => simpa [e] using hs
    · simp_all
  obtain ⟨I,hI⟩ := (representable_iff _).mpr h.length_eq
  exact ⟨I, (valid_iff I).mp (hI.symm ▸ h),
    show Unary.fields ((asFrontier I).target :: (asFrontier I).numbers) = s by rw [hI]; exact he⟩

theorem normalize_eq (s : List Bool) : normalize s = asFrontier (Unary.total s).val := by
  by_cases h : ∃ I, Valid3P I ∧ Unary.encode I = s
  · obtain ⟨I,hI,rfl⟩ := h
    rw [normalize,receive_encode,Unary.total_encode hI,
      ite_eq_left ((good_iff _).mpr ((valid_iff I).mpr hI))]
  · rw [normalize,Unary.total_invalid h,
      ite_eq_right (fun ht => h (receive_valid ((good_iff _).mp ht)))]

end TTOrder.ThreePartitionCompat
