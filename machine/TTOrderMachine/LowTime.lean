module

public import TTOrder.Cost.Low.Order
public import TTOrderMachine.Components
public import TTOrderMachine.FlatHigh
public import TTOrderMachine.WalkTime

/-! Bounded rank shifts and the endpoint search on encoded words. -/

@[expose] public section
namespace TTOrder.Low
open Queue Cslib.Encoding Turing.MultiTapeTM ComputableInPolyTime

variable {X : Type} {e : X ↪ List Bool} {g C : X → Word} {i j : X → ℕ}
  {r : X → Word → ℕ}

def Fast (e : X ↪ List Bool) (r : X → Word → ℕ) :=
  ComputableInPolyTime (fun p : X × Word => r p.1 p.2) (encProd e encWord) encUnary

theorem Fast.pull (h : Fast e r) {A : Type} {c : A ↪ List Bool} {f : A → X}
    (hf : ComputableInPolyTime f c e) : Fast c (fun x => r (f x)) := by
  unfold Fast at *
  exact h.comp ((hf.comp (fst _ _)).prod (snd _ _))

theorem Fast.probe_time (h : Fast e r) (b : ℕ) : Fast e (fun x => probe b (r x)) := by
  unfold Fast at *
  exact unary_min.comp ((unary_add' h (const (4-b))).prod (const 5))

theorem Fast.direct_time (h : Fast e r) (hg : ComputableInPolyTime g e encWord) :
    ComputableInPolyTime (fun x => direct (g x) (r x)) e encWord :=
  listGetDWithInput (FlatHigh.solve_time (r := fun x => probe 2 (r x)) hg
    (h.probe_time 2) (const []) hg) (const 0) []

theorem Fast.pair_time (h : Fast e r) (hg : ComputableInPolyTime g e encWord)
    (hc : ComputableInPolyTime C e encWord) (hi : ComputableInPolyTime i e encUnary)
    (hj : ComputableInPolyTime j e encUnary) :
    ComputableInPolyTime (fun x => pair (g x) (r x) (C x) (i x) (j x)) e encBatch := by
  have hm := FlatHigh.solve_time (r := fun x => probe 3 (r x)) hg (h.probe_time 3)
    (FlatBook.one_time hi) (minus_time hc (FlatBook.one_time hj))
  have hx := fst e encWord
  have hw := snd e encWord
  have hu := (cons encUnary).comp ((hi.comp hx).prod hw)
  have ht := (listAppend encUnary).comp (hu.prod (FlatBook.one_time (hj.comp hx)))
  exact ite' (decide_eq' hi hj) (const [])
    (mapWithInput (f := fun x w => i x :: w ++ [j x]) hm ht)

theorem Fast.choose_time (h : Fast e r) (hg : ComputableInPolyTime g e encWord)
    (hc : ComputableInPolyTime C e encWord) :
    ComputableInPolyTime (fun x => choose (g x) (r x) (C x)) e encWord := by
  have hx := fst e encUnary
  have hi := snd e encUnary
  have hu := fst (encProd e encUnary) encUnary
  have hj := snd (encProd e encUnary) encUnary
  have hp := hx.comp hu
  have hpair := (h.pull hp).pair_time (hg.comp hp) (hc.comp hp) (hi.comp hu) hj
  have hl := flatMapWithInput (f := fun x : X × ℕ => pair (g x.1) (r x.1) (C x.1) x.2)
    (hc.comp hx) hpair
  have ht := flatMapWithInput (f := fun x i => (C x).flatMap (pair (g x) (r x) (C x) i)) hc hl
  have hd := ite' (unary_le' ((length_list _).comp hc) (const 1))
    ((cons encWord).comp (hc.prod (const []))) ht
  exact listGetDWithInput hd (const 0) []

end TTOrder.Low
