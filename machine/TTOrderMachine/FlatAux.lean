module

public import TTOrder.Cost.FlatAux
public import TTOrderMachine.FlatAux.Build
public import TTOrderMachine.FlatAux.Rank

/-! The time bound is uniform in the train, sets, pivot and output
coefficients. Only the field operations and pivot size are fixed. -/

@[expose] public section
namespace TTOrder.FlatAux
open Auxiliary Product Encoding Local Cslib.Encoding Turing.MultiTapeTM ComputableInPolyTime

variable {K X : Type} [Field K] {d : X ↪ List Bool} {e : K ↪ List Bool}
  {m x a b : X → ℕ} {t : X → FlatChannels.Layer K} {g : X → Flat.Block K}
  {u : X → Flat.Data K} {l r B : X → Queue.Word} {z : X → FlatPivot.Raw K}
  {O : X → Output K}

theorem goal_time {x : X → ℕ} (hx : ComputableInPolyTime x d encUnary)
    (hb : ComputableInPolyTime B d FlatBook.wordCode) :
    ComputableInPolyTime (fun p => goal (x p) (B p)) d FlatBook.wordCode := by
  have hf := filterWithInput (test := fun p i => decide (i ∈ B p)) (range.comp hx)
    (decide_mem (hb.comp (fst _ _)) (snd _ _))
  exact (listAppend encUnary).comp (hf.prod (FlatBook.one_time hx))

theorem solve_time (j : ℕ) (op : Operations e) {a : Ranker K} (ha : Ranker.Timed e a)
    (hu : ComputableInPolyTime u d (Flat.encData e))
    (hl : ComputableInPolyTime l d FlatBook.wordCode)
    (hr : ComputableInPolyTime r d FlatBook.wordCode)
    (hb : ComputableInPolyTime B d FlatBook.wordCode)
    (hz : ComputableInPolyTime z d (FlatPivot.encRaw e))
    (ho : ComputableInPolyTime O d (encOutput e)) :
    ComputableInPolyTime (fun p => solve a j (u p) (l p) (r p) (B p) (z p) (O p)) d
      (encList FlatBook.wordCode) := by
  have ht := build_time j op hu hl hr hb hz ho
  have hn := (length (Flat.encBlock e)).comp hu
  have hg := range.comp (unary_add' hn (const 2))
  unfold Ranker.Timed at ha
  have hq := ha.comp ((ht.comp (fst d FlatBook.wordCode)).prod (snd d FlatBook.wordCode))
  exact FlatHigh.solve_time (r := fun p =>
    a.ask (build j (u p) (l p) (r p) (B p) (z p) (O p))) hg hq
    (FlatBook.one_time hn) (goal_time hn hb)

end TTOrder.FlatAux
