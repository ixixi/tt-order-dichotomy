module

public import TTOrderMachine.Unary
public import TTOrder.Cost.Path.Scan
import CslibFrontier.Tactic.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString

/-! Unary input to the sequence of middle cores. A constant output
function on the token alphabet may write a whole fixed-size core. -/

@[expose] public section
namespace TTOrder.ThreePartitionCompat

open Cslib.Complexity Cslib.Encoding Turing.MultiTapeTM ComputableInPolyTime
open Path

private def itemTag (a k : ℕ) : Bool × Bool :=
  (decide (k % 2 = 0),decide (9 ≤ k ∧ k ≤ 9+4*a ∧ k % 4 = 3))

private def tagColor (p : Bool × Bool) : Color :=
  if p.1 then neutral else if p.2 then 0 else 1

private theorem tagColor_eq (a k : ℕ) : tagColor (itemTag a k) = itemColor a k := by
  simp [itemTag,tagColor,itemColor]

theorem itemStep_time (f : Token → List Bool) :
    ComputableInPolyTime (fun p : ℕ × ℕ => f (itemStep p.1 p.2))
      (encProd encUnary encUnary) encBits := by
  let data := fun p : ℕ × ℕ =>
    ((decide (p.2 = 0),itemTag p.1 p.2),(decide (p.2 < 4*p.1+17),itemTag p.1 (p.2+1)))
  let side := encProd encBool (encProd encBool encBool)
  have hd : ComputableInPolyTime data (encProd encUnary encUnary) (encProd side side) := by
    polytime [data,itemTag]
  let g := fun t : (Bool × Bool × Bool) × (Bool × Bool × Bool) =>
    f (itemToken (if t.1.1 then ∅ else {tagColor t.1.2}) (if t.2.1 then {tagColor t.2.2} else ∅))
  have he : (fun p : ℕ × ℕ => f (itemStep p.1 p.2)) = g ∘ data := by
    funext p
    simp [Function.comp,g,data,tagColor_eq,itemStep]
  rw [he]
  exact (of_finite g).comp hd

private def clockTag (B k : ℕ) : Bool × Bool :=
  (decide (k % clockPeriod B = 2*B+1),decide (k % 2 = 0))

private def tagSlot (p : Bool × Bool) : Finset Color :=
  if p.1 then {1,neutral} else {if p.2 then 0 else 1}

private theorem tagSlot_eq (B k : ℕ) : tagSlot (clockTag B k) = clockSlot B k := by
  simp [clockTag,tagSlot,clockSlot]

theorem clockStep_time (f : Token → List Bool) :
    ComputableInPolyTime (fun p : ℕ × ℕ => f (clockStep p.1 p.2))
      (encProd encUnary encUnary) encBits := by
  let data := fun p : ℕ × ℕ => (clockTag p.1 p.2,clockTag p.1 (p.2+1))
  let side := encProd encBool encBool
  have hd : ComputableInPolyTime data (encProd encUnary encUnary) (encProd side side) := by
    polytime [data,clockTag,clockPeriod]
  let g := fun t : (Bool × Bool) × (Bool × Bool) =>
    f (clockToken (tagSlot t.1) (tagSlot t.2))
  have he : (fun p : ℕ × ℕ => f (clockStep p.1 p.2)) = g ∘ data := by
    funext p
    simp [Function.comp,g,data,tagSlot_eq,clockStep]
  rw [he]
  exact (of_finite g).comp hd

def itemBits (f : Token → List Bool) (a : ℕ) : List Bool :=
  (List.range (4*a+18)).flatMap fun k => f (itemStep a k)

def clockBits (f : Token → List Bool) (B m : ℕ) : List Bool :=
  (List.range (m*(2*B+2)-2)).flatMap fun k => f (clockStep B k)

def bodyBits (f : Token → List Bool) (x : ThreePartitionInstance) : List Bool :=
  x.numbers.flatMap (itemBits f) ++ clockBits f x.target x.numGroups

theorem itemBits_time (f : Token → List Bool) :
    ComputableInPolyTime (itemBits f) encUnary encBits := by
  have hl : ComputableInPolyTime (fun a : ℕ => List.range (4*a+18))
      encUnary (encList encUnary) := by polytime
  exact flatMapToBitsWithInput (f := fun a k => f (itemStep a k)) hl (itemStep_time f)

theorem clockBits_time (f : Token → List Bool) :
    ComputableInPolyTime (fun p : ℕ × ℕ => clockBits f p.1 p.2)
      (encProd encUnary encUnary) encBits := by
  have hl : ComputableInPolyTime (fun p : ℕ × ℕ => List.range (p.2*(2*p.1+2)-2))
      (encProd encUnary encUnary) (encList encUnary) := by polytime
  exact flatMapToBitsWithInput (f := fun p k => f (clockStep p.1 k)) hl
    ((clockStep_time f).comp ((fst' (fst' id')).prod (snd' id')))

theorem bodyBits_time (f : Token → List Bool) :
    ComputableInPolyTime (bodyBits f) encThreePartitionUnary encBits := by
  have hi : ComputableInPolyTime (fun x : ThreePartitionInstance => x.numbers.flatMap (itemBits f))
      encThreePartitionUnary encBits :=
    flatMapToBitsWithInput (f := fun _ => itemBits f)
      (encThreePartitionUnary_numbers_polyTime id') ((itemBits_time f).comp (snd' id'))
  have hc : ComputableInPolyTime (fun x : ThreePartitionInstance => clockBits f x.target x.numGroups)
      encThreePartitionUnary encBits := (clockBits_time f).comp
      ((encThreePartitionUnary_target_polyTime id').prod (encThreePartitionUnary_numGroups_polyTime id'))
  exact bitsAppend hi hc

private theorem range_eq (n : ℕ) : List.range n = (List.finRange n).map Fin.val := by
  apply List.ext_getElem
  · simp
  intro i hi hi'
  simp

theorem itemBits_eq (f : Token → List Bool) {I : Instance} (i : Item I) :
    itemBits f (I.a i) = ((itemList i).map Prod.snd).flatMap f := by
  simp only [itemBits,range_eq,itemList,List.ofFn_eq_map,List.flatMap_map]

theorem clockBits_eq (f : Token → List Bool) (I : Instance) :
    clockBits f I.B I.m = ((clockList I).map Prod.snd).flatMap f := by
  rw [clockBits,show I.m*(2*I.B+2)-2 = clockSteps I-1 by unfold clockSteps clockPeriod; omega]
  simp only [range_eq,clockList,List.ofFn_eq_map,List.flatMap_map]

/-- Each printed token consumes precisely the corresponding physical axis
in the order used by the mathematical construction. -/
theorem bodyBits_asFrontier (f : Token → List Bool) (I : Instance) :
    bodyBits f (asFrontier I) =
      ((((List.finRange (3*I.m)).flatMap (itemList (I := I))) ++ clockList I).map Prod.snd).flatMap f := by
  simp only [bodyBits,asFrontier,List.ofFn_eq_map,List.map_append,List.flatMap_append,
    List.map_flatMap,List.flatMap_assoc,List.flatMap_map]
  rw [clockBits_eq]
  simp only [itemBits_eq,List.flatMap_map]

end TTOrder.ThreePartitionCompat
