module

public import TTOrder.Cost.Queue.Restore
public import TTOrderMachine.GateTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat

/-! Compile the score comparison and all candidate insertions. -/

@[expose] public section
namespace TTOrder.Queue
open Cslib.Encoding Turing.MultiTapeTM ComputableInPolyTime

abbrev encRow := encList encBatch

variable {X Y : Type} {e : X ↪ List Bool} {d : Y ↪ List Bool} {l : X → Batch}
  {a : X → Word → Row} {u t w b z : X → Word} {i : X → ℕ}

def RowFast (e : X ↪ List Bool) (a : X → Word → Row) :=
  ComputableInPolyTime (fun p : X × Word => a p.1 p.2) (encProd e encWord) encRow

theorem RowFast.atWord (h : RowFast e a) {f : Y → X} {B : Y → Word}
    (hf : ComputableInPolyTime f d e) (hb : ComputableInPolyTime B d encWord) :
    ComputableInPolyTime (fun y => a (f y) (B y)) d encRow :=
  ComputableInPolyTime.comp h (hf.prod hb)

theorem RowFast.pull (h : RowFast e a) {f : Y → X} (hf : ComputableInPolyTime f d e) :
    RowFast d (fun y => a (f y)) := h.atWord (hf.comp (fst _ _)) (snd _ _)

theorem marks_time {f : X → Row} (h : ComputableInPolyTime f e encRow) :
    ComputableInPolyTime (fun x => marks (f x)) e (encList encBool) :=
  mapWithInput (f := fun _ y => !decide (y = ([] : Batch))) h
    (bool_not.comp (decide_eq' (snd _ _) (const [])))

theorem coversRow_time {f g : X → Row} (h : ComputableInPolyTime f e encRow)
    (k : ComputableInPolyTime g e encRow) :
    ComputableInPolyTime (fun x => coversRow (f x) (g x)) e encBool := by
  have hu := (ComputableInPolyTime.zip encBool encBool).comp ((marks_time h).prod (marks_time k))
  have hp := snd e (encProd encBool encBool)
  exact allWithInput (test := fun _ (p : Bool × Bool) => !p.1 || p.2) hu
    (bool_or' (bool_not.comp (fst' hp)) (snd' hp))

theorem RowFast.score_time (h : RowFast e a) (hl : ComputableInPolyTime l e encBatch)
    (hz : ComputableInPolyTime z e encWord) :
    ComputableInPolyTime (fun x => score (l x) (a x) (z x)) e encUnary := by
  have hp := fst e encWord
  exact (length_list _).comp (filterWithInput
    (test := fun x B => coversRow (a x B) (a x (z x))) hl
    (coversRow_time (h.atWord hp (snd _ _)) (h.atWord hp (hz.comp hp))))

theorem RowFast.best_time (h : RowFast e a) (hl : ComputableInPolyTime l e encBatch) :
    ComputableInPolyTime (fun x => (best (l x) (a x)).getD 0 []) e encWord := by
  have hp := fst e encWord
  have hx := fst (encProd e encWord) encWord
  have ht := hp.comp hx
  have hs := fun (z : (X × Word) × Word → Word) (hz : ComputableInPolyTime z _ encWord) => (h.pull ht).score_time (hl.comp ht) hz
  have hh := unary_le' (hs _ (snd _ _)) (hs _ ((snd e encWord).comp hx))
  have ha := allWithInput (test := fun (p : X × Word) B =>
    decide (score (l p.1) (a p.1) B ≤ score (l p.1) (a p.1) p.2)) (hl.comp hp) hh
  exact listGetDWithInput (filterWithInput (test := fun x Z =>
    (l x).all fun B => decide (score (l x) (a x) B ≤ score (l x) (a x) Z)) hl ha) (const 0) []

theorem pool_time {f : X → Row} (h : ComputableInPolyTime f e encRow) :
    ComputableInPolyTime (fun x => pool (f x)) e encBatch := by
  have hv := (ComputableInPolyTime.flatten encWord).comp h
  have hr := mapWithInput (f := fun _ y => List.reverse y) hv
    ((listReverse encUnary).comp (snd _ _))
  exact (cons encWord).comp ((const []).prod ((listAppend encWord).comp (hv.prod hr)))

theorem patch_time (hw : ComputableInPolyTime w e encWord) (hb : ComputableInPolyTime b e encWord)
    (hi : ComputableInPolyTime i e encUnary) (hu : ComputableInPolyTime u e encWord)
    (ht : ComputableInPolyTime t e encWord) :
    ComputableInPolyTime (fun x => patch (w x) (b x) (i x) (u x) (t x)) e encWord := by
  have hp := minus_time (listTakeWithInput hw hi) hb
  have hs := minus_time (listDropWithInput hw hi) hb
  have hx := (listAppend encUnary).comp (hp.prod hu)
  exact (listAppend encUnary).comp (((listAppend encUnary).comp (hx.prod ht)).prod hs)

theorem RowFast.fill_time (h : RowFast e a) (hl : ComputableInPolyTime l e encBatch)
    (hz : ComputableInPolyTime z e encWord) (hw : ComputableInPolyTime w e encWord) :
    ComputableInPolyTime (fun x => fill (l x) (a x) (z x) (w x)) e encBatch := by
  have h₁ := fst e encWord
  have h₂ := fst (encProd e encWord) encUnary
  have h₃ := fst (encProd (encProd e encWord) encUnary) encWord
  have h₄ := fst (encProd (encProd (encProd e encWord) encUnary) encWord) encWord
  have hx := (h₁.comp h₂).comp h₃
  have hp := patch_time (hw.comp (hx.comp h₄)) ((snd e encWord).comp ((h₂.comp h₃).comp h₄))
    ((snd (encProd e encWord) encUnary).comp (h₃.comp h₄))
    ((snd _ encWord).comp h₄) (snd _ _)
  have hu := mapWithInput (f := fun (q : ((X × Word) × ℕ) × Word) =>
    patch (w q.1.1.1) q.1.1.2 q.1.2 q.2) (pool_time (h.atWord hx (hz.comp hx))) hp
  have ht := flatMapWithInput (f := fun (q : (X × Word) × ℕ) u =>
    (pool (a q.1.1 (z q.1.1))).map (patch (w q.1.1) q.1.2 q.2 u))
    (pool_time (h.atWord (h₁.comp h₂) ((snd e encWord).comp h₂))) hu
  have hg := range.comp (unary_succ.comp ((length_list _).comp (hw.comp h₁)))
  have hi := flatMapWithInput (f := fun (q : X × Word) i =>
    (pool (a q.1 q.2)).flatMap fun u => (pool (a q.1 (z q.1))).map (patch (w q.1) q.2 i u)) hg ht
  exact flatMapWithInput (f := fun x B => (List.range ((w x).length+1)).flatMap fun i =>
    (pool (a x B)).flatMap fun u => (pool (a x (z x))).map (patch (w x) B i u)) hl hi

end TTOrder.Queue
