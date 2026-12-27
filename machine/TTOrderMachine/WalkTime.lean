module

public import TTOrder.Cost.Queue.Walk
public import TTOrderMachine.QueueTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership

/-! Canonical axis sets and testing a proposed path. -/

@[expose] public section
namespace TTOrder.Queue
open Cslib.Encoding Turing.MultiTapeTM ComputableInPolyTime

variable {X : Type} {e : X ↪ List Bool} {a b g w : X → Word}

theorem minus_time (ha : ComputableInPolyTime a e encWord) (hb : ComputableInPolyTime b e encWord) :
    ComputableInPolyTime (fun x => minus (a x) (b x)) e encWord :=
  filterWithInput (test := fun x i => !(decide (i ∈ b x))) ha
    (bool_not.comp (decide_mem (hb.comp (fst _ _)) (snd _ _)))

theorem restrict_time (ha : ComputableInPolyTime a e encWord) (hb : ComputableInPolyTime b e encWord) :
    ComputableInPolyTime (fun x => restrict (a x) (b x)) e encWord :=
  filterWithInput (test := fun x i => decide (i ∈ b x)) ha
    (decide_mem (hb.comp (fst _ _)) (snd _ _))

theorem sameAxes_time (ha : ComputableInPolyTime a e encWord) (hb : ComputableInPolyTime b e encWord) :
    ComputableInPolyTime (fun x => sameAxes (a x) (b x)) e encBool :=
  bool_and' (decide_eq' ((length_list _).comp ha) ((length_list _).comp hb))
    (allWithInput (test := fun x i => decide (i ∈ b x)) ha
      (decide_mem (hb.comp (fst _ _)) (snd _ _)))

theorem verify_time {cut : X → Word → Bool}
    (hc : ComputableInPolyTime (fun p : X × Word => cut p.1 p.2) (encProd e encWord) encBool)
    (hg : ComputableInPolyTime g e encWord) (ha : ComputableInPolyTime a e encWord)
    (hb : ComputableInPolyTime b e encWord) (hw : ComputableInPolyTime w e encWord) :
    ComputableInPolyTime (fun x => verify (cut x) (g x) (a x) (b x) (w x)) e encBool := by
  have hp := fst e encUnary
  have hi := snd e encUnary
  have hl := listTakeWithInput (hw.comp hp) hi
  have hs := restrict_time (hg.comp hp) ((listAppend encUnary).comp ((ha.comp hp).prod hl))
  exact bool_and' (sameAxes_time (minus_time hb ha) hw)
    (allWithInput (test := fun x i => cut x (restrict (g x) (a x ++ (w x).take i)))
      (range.comp (unary_succ.comp ((length_list _).comp hw))) (hc.comp (hp.prod hs)))

end TTOrder.Queue
