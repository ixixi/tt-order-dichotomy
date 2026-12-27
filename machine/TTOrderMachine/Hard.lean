module

public import TTOrderMachine.Normalize
public import TTOrderMachine.Header
public import TTOrderMachine.Tokens
public import TTOrder.Cost.Path.Concrete
import CslibFrontier.Tactic.PolyTime

/-! A polynomial-time map into the actual input language.
Only the two fixed coefficient words for zero and one occur in its range. -/

@[expose] public section
namespace TTOrder

open Cslib.Complexity Cslib.Encoding Turing.MultiTapeTM ComputableInPolyTime

variable {K : Type} [Field K] {c : Encoding.Code K}

namespace ThreePartitionCompat

def printTrain (c : Encoding.Code K) (t : ℕ) (x : ThreePartitionInstance) : List Bool :=
  let core := Path.bodyBits c t
  header t (6*x.numGroups*x.target + 56*x.numGroups + 2) ++
  Path.firstBits c t Path.l1 ++
  (core Path.l2 ++ core Path.l3 ++ bodyBits core x ++ core Path.r1 ++ core Path.r2) ++
  Path.lastBits c t Path.r3

theorem printTrain_time (c : Encoding.Code K) (t : ℕ) :
    ComputableInPolyTime (printTrain c t) encThreePartitionUnary encBits := by
  have hn : ComputableInPolyTime (fun x : ThreePartitionInstance =>
      6*x.numGroups*x.target + 56*x.numGroups + 2) encThreePartitionUnary encUnary := by polytime
  exact bitsAppend (bitsAppend (bitsAppend ((header_time t).comp hn) (const _))
    (bitsAppend (bitsAppend (bitsAppend (bitsAppend (const _) (const _))
      (bodyBits_time (Path.bodyBits c t))) (const _)) (const _))) (const _)

theorem printTrain_eq (c : Encoding.Code K) (t : ℕ) {I : Instance} (h : Valid3P I) :
    printTrain c t (asFrontier I) = Encoding.encode c ((Path.concrete K I).pad t) := by
  rw [Path.encode_concrete,Path.inside_length h]
  simp only [printTrain,bodyBits_asFrontier,header,Path.inside,Path.middle,
    List.flatMap_map,List.flatMap_append,List.flatMap_cons,List.flatMap_nil,
    List.append_nil,List.append_assoc]
  rfl

end ThreePartitionCompat

open ThreePartitionCompat

def hardMap (c : Encoding.Code K) (t : ℕ) (s : List Bool) : List Bool :=
  printTrain c t (normalize s)

theorem hardMap_time (c : Encoding.Code K) (t : ℕ) :
    ComputableInPolyTime (hardMap c t) encBits encBits :=
  (printTrain_time c t).comp normalize_time

theorem hardMap_eq (c : Encoding.Code K) (t : ℕ) (s : List Bool) :
    hardMap c t s = Encoding.encode c ((Path.concrete K (Unary.total s).val).pad t) := by
  rw [hardMap,normalize_eq,printTrain_eq c t (Unary.total s).property]

def language (r : Encoding.Reader c) (b : ℕ) : Set (List Bool) :=
  {s | Encoding.Accepts r b s}

theorem hardMap_iff (r : Encoding.Reader c) (t : ℕ) (s : List Bool) :
    s ∈ unaryLanguage ↔ hardMap c t s ∈ language r (5+t) := by
  rw [hardMap_eq]
  exact (Path.concrete_accepts r (Unary.total s).property t).symm

/-- A reduction on every input string with a fixed target width and a fixed field. -/
theorem fixed_width_reduction (r : Encoding.Reader c) (t : ℕ) :
    PolyTimeReducible encBits encBits unaryLanguage (language r (5+t)) :=
  ⟨hardMap c t,hardMap_time c t,hardMap_iff r t⟩

/-- Target width at least five. The reduction works for any fixed reader. -/
theorem hard_of_three_partition (r : Encoding.Reader c) (b : ℕ) (hb : 5 ≤ b) :
    NPHard encBits (language r b) := by
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le hb
  exact unary_npComplete.2.trans (fixed_width_reduction r t)

end TTOrder
