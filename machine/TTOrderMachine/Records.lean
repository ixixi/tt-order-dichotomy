module

public import TTOrder.Clock.Instance
public import CslibFrontier.Computability.Complexity.Problems.ThreePartition

/-!
# Comparing the two unary 3-Partition conventions

The translation preserves the order of the items, including repeated sizes.
The two serializations are different. The language theorem below uses TTOrder's
serialization on both sides and makes no computational cost claim.
-/

@[expose] public section
namespace TTOrder.ThreePartitionCompat

open Cslib.Complexity

/-- Keep the target, group count and every indexed size. -/
def asFrontier (I : Instance) : ThreePartitionInstance :=
  ⟨List.ofFn I.a, I.m, I.B⟩

/-- The list length is a type constraint in TTOrder and a validity condition in Frontier. -/
theorem representable_iff (x : ThreePartitionInstance) :
    (∃ I, asFrontier I = x) ↔ x.numbers.length = 3 * x.numGroups := by
  constructor
  · rintro ⟨I, rfl⟩
    exact List.length_ofFn
  · intro h
    refine ⟨⟨x.numGroups, x.target, fun i => x.numbers.get (Fin.cast h.symm i)⟩, ?_⟩
    apply ThreePartitionInstance.ext
    · exact (List.ofFn_congr h x.numbers.get).symm.trans (List.ofFn_get _)
    · rfl
    · rfl

theorem valid_iff (I : Instance) : (asFrontier I).Valid ↔ Valid3P I := by
  constructor
  · rintro ⟨hm, _, hs, hb⟩
    change 0 < I.m at hm
    have bounds (i : Item I) : I.B < 4 * I.a i ∧ 2 * I.a i < I.B :=
      hb (I.a i) (List.mem_ofFn.mpr ⟨i, rfl⟩)
    have hB := (bounds ⟨0, by omega⟩).2
    refine ⟨hm, by omega, fun i => ⟨?_, bounds i⟩, ?_⟩
    · have hi := (bounds i).1
      omega
    · simpa only [asFrontier, List.sum_ofFn] using hs
  · rintro ⟨hm, _, hb, hs⟩
    refine ⟨hm, List.length_ofFn, ?_, ?_⟩
    · simpa only [asFrontier, List.sum_ofFn] using hs
    · intro a ha
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp ha
      exact (hb i).2

/-- Positions identify items even when two entries have the same size. -/
def positions (I : Instance) : Fin (asFrontier I).numbers.length ≃ Item I :=
  finCongr List.length_ofFn

theorem packing_iff (I : Instance) (b : Item I → Bin I) :
    IsThreePartition (asFrontier I) (fun i => b (positions I i)) ↔ Packing I b := by
  have entry (i : Fin (asFrontier I).numbers.length) :
      (asFrontier I).numbers[i] = I.a (positions I i) := List.get_ofFn I.a i
  unfold IsThreePartition Packing
  apply forall_congr'
  intro j
  rw [Finset.sum_filter]
  simp only [entry]
  change Bin I at j
  exact iff_of_eq (congrArg (· = I.B)
    ((positions I).sum_comp (fun i => if b i = j then I.a i else 0)))

theorem mem_iff (I : Instance) :
    asFrontier I ∈ ThreePartition ↔ Valid3P I ∧ ∃ b, Packing I b := by
  change ((asFrontier I).Valid ∧ ∃ b, IsThreePartition (asFrontier I) b) ↔ _
  rw [valid_iff]
  apply and_congr_right'
  constructor
  · rintro ⟨b, hb⟩
    refine ⟨fun i => b ((positions I).symm i), (packing_iff I _).mp ?_⟩
    simpa only [Equiv.symm_apply_apply] using hb
  · rintro ⟨b, hb⟩
    exact ⟨_, (packing_iff I b).mpr hb⟩

/-- All TTOrder words, with malformed inputs rejected by both predicates.
The right side uses the same target-first fields and omits the explicit group count. -/
theorem unary_iff (s : List Bool) :
    (∃ b, Packing (Unary.total s).val b) ↔
      ∃ x : ThreePartitionInstance, x ∈ ThreePartition ∧
        Unary.fields (x.target :: x.numbers) = s := by
  rw [valid_packing]
  constructor
  · rintro ⟨I, hi, hs, hp⟩
    exact ⟨asFrontier I, (mem_iff I).mpr ⟨hi, hp⟩, hs⟩
  · rintro ⟨x, hx, hs⟩
    obtain ⟨I, rfl⟩ := (representable_iff x).mpr hx.1.length_eq
    obtain ⟨hi, hp⟩ := (mem_iff I).mp hx
    exact ⟨I, hi, hs, hp⟩

/-- A fixed Frontier record states its group count explicitly. The length check is
needed when that field is omitted from the TTOrder word. -/
theorem record_iff (x : ThreePartitionInstance) :
    x ∈ ThreePartition ↔ x.numbers.length = 3 * x.numGroups ∧
      ∃ b, Packing (Unary.total (Unary.fields (x.target :: x.numbers))).val b := by
  constructor
  · intro h
    exact ⟨h.1.length_eq, (unary_iff _).mpr ⟨x, h, rfl⟩⟩
  · rintro ⟨hlen, hp⟩
    obtain ⟨I, rfl⟩ := (representable_iff x).mpr hlen
    obtain ⟨J, hv, he, hb⟩ := (valid_packing (Unary.encode I)).mp hp
    have heq : J = I := by
      have hparse := congrArg Unary.parse he
      simpa only [Unary.parse_encode, Option.some.injEq] using hparse
    subst J
    exact (mem_iff I).mpr ⟨hv, hb⟩

/-- The two records below differ only in the group count. Forgetting it without
checking the length would accept the second, malformed record. -/
theorem count_matters :
    (⟨[1, 1, 1], 1, 3⟩ : ThreePartitionInstance) ∈ ThreePartition ∧
    (⟨[1, 1, 1], 2, 3⟩ : ThreePartitionInstance) ∉ ThreePartition := by
  constructor
  · refine (mem_iff ⟨1, 3, fun _ => 1⟩).mpr ⟨by decide, fun _ => 0, ?_⟩
    unfold Packing
    decide
  · intro h
    exact (by decide : (3 : ℕ) ≠ 3 * 2) h.1.length_eq

open Cslib.Encoding Turing.MultiTapeTM

/-- Frontier frames the list and the group count, then writes the raw unary target. -/
theorem frontier_encoding (x : ThreePartitionInstance) :
    encThreePartitionUnary x =
      delimit (encList encUnary x.numbers) ++
        (delimit (encUnary x.numGroups) ++ encUnary x.target) := rfl

theorem frontier_length (x : ThreePartitionInstance) :
    (encThreePartitionUnary x).length =
      4 * x.numbers.sum + 2 * x.numbers.length + 2 * x.numGroups + x.target + 2 := by
  rw [frontier_encoding, List.length_append, List.length_append,
    length_delimit, length_delimit, Cslib.Encoding.length_encList]
  simp only [encUnary_apply, List.length_replicate]
  rw [show x.numbers.map (fun a => a) = x.numbers from List.map_id _]
  omega

/-- The same instance always has a strictly shorter TTOrder encoding. -/
theorem length_lt (I : Instance) :
    (Unary.encode I).length < (encThreePartitionUnary (asFrontier I)).length := by
  rw [frontier_length, Unary.encode, Unary.length_fields]
  simp only [asFrontier, List.length_cons, List.sum_cons]
  omega

end TTOrder.ThreePartitionCompat
