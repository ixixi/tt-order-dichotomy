module

public import TTOrderMachine.FlatBook.Survey

/-! Compile the complete list of usable interiors from the ground order
and the capped rank routine. The time bound holds on all inputs, even
when the data fail the semantic assumptions of `entries_correct`. -/

@[expose] public section
namespace TTOrder.FlatBook
open Queue Cslib.Encoding Turing.MultiTapeTM ComputableInPolyTime

variable {P : Type} {e : P ↪ List Bool} {g : P → Word} {r : P → Ask}
  {L R B X : P → Word} {i j : P → ℕ}

theorem crosses_time (hg : ComputableInPolyTime g e wordCode)
    (hX : ComputableInPolyTime X e wordCode) (hb : ComputableInPolyTime B e wordCode) :
    ComputableInPolyTime (fun x => crosses (g x) (X x) (B x)) e encBool := by
  have hu := neg_time hg hX
  have hv := neg_time hg hb
  exact bool_and' (bool_and' (bool_and' (meets_time hb hX)
    (meets_time hb hu)) (meets_time hv hX)) (meets_time hv hu)

theorem Fast.clean_time (h : Fast e g r) (hb : ComputableInPolyTime B e wordCode) :
    ComputableInPolyTime (fun x => clean (g x) (r x) (B x)) e encBool := by
  have hp := fst e encUnary
  have hi := snd e encUnary
  have hq := fst (encProd e encUnary) encUnary
  have hj := snd (encProd e encUnary) encUnary
  have ht := fst (encProd (encProd e encUnary) encUnary) encUnary
  have ha := snd (encProd (encProd e encUnary) encUnary) encUnary
  have hu := hp.comp hq
  have hv := hu.comp ht
  have hc := (h.pull hv).least_time ((hi.comp hq).comp ht) (hj.comp ht) (one_time ha)
  have hz := bool_not.comp (crosses_time (h.axes.comp hv) hc (hb.comp hv))
  have hy := allWithInput (test := fun (x : (P × ℕ) × ℕ) a =>
    !crosses (g x.1.1) (least (g x.1.1) (r x.1.1) x.1.2 x.2 [a]) (B x.1.1))
    (h.axes.comp hu) hz
  have hw := allWithInput (test := fun (x : P × ℕ) j => (g x.1).all fun a =>
    !crosses (g x.1) (least (g x.1) (r x.1) x.2 j [a]) (B x.1)) (h.axes.comp hp) hy
  exact allWithInput (test := fun x i => (g x).all fun j => (g x).all fun a =>
    !crosses (g x) (least (g x) (r x) i j [a]) (B x)) h.axes hw

theorem Fast.valid_time (h : Fast e g r) (hb : ComputableInPolyTime B e wordCode)
    (hx : ComputableInPolyTime X e wordCode) :
    ComputableInPolyTime (fun x => valid (g x) (r x) (B x) (X x)) e encBool := by
  have hy := rest_time h.axes hx hb
  exact bool_and' (bool_and' (bool_and' (bool_not.comp (decide_eq' hx (const [])))
    (bool_not.comp (decide_eq' hy (const [])))) (unary_le' (h.cut_time hx) (const 2)))
    (unary_le' (h.cut_time hy) (const 2))

theorem Fast.choices_time (h : Fast e g r) (hb : ComputableInPolyTime B e wordCode) :
    ComputableInPolyTime (fun x => choices (g x) (r x) (B x)) e (encList wordCode) := by
  have hp := fst e encUnary
  have hi := snd e encUnary
  have hq := fst (encProd e encUnary) encUnary
  have hj := snd (encProd e encUnary) encUnary
  have hu := hp.comp hq
  have hx := (h.pull hu).least_time (hi.comp hq) hj (hb.comp hu)
  have hy := mapWithInput (f := fun (x : P × ℕ) j =>
    diff (g x.1) (least (g x.1) (r x.1) x.2 j (B x.1)) (B x.1)) (h.axes.comp hp)
    (diff_time (h.axes.comp hu) hx (hb.comp hu))
  have hz := flatMapWithInput (f := fun x i => (g x).map fun j =>
    diff (g x) (least (g x) (r x) i j (B x)) (B x)) h.axes hy
  have ht := fst e wordCode
  exact filterWithInput (test := fun x => valid (g x) (r x) (B x)) hz
    ((h.pull ht).valid_time (hb.comp ht) (snd e wordCode))

theorem Fast.accept_time (h : Fast e g r) (hb : ComputableInPolyTime B e wordCode) :
    ComputableInPolyTime (fun x => accept (g x) (r x) (B x)) e encBool := by
  have hc := neg_time h.axes hb
  exact bool_and' (bool_and' (bool_and' (bool_and' (bool_not.comp (decide_eq' hb (const [])))
    (bool_not.comp (decide_eq' hc (const [])))) (decide_eq' (h.cut_time hb) (const 2)))
    (h.clean_time hb)) (bool_not.comp (decide_eq' (h.choices_time hb) (const [])))

theorem Fast.entries_time (h : Fast e g r) :
    ComputableInPolyTime (fun x => entries (g x) (r x)) e (encList entryCode) := by
  have hp := fst e wordCode
  have hb := snd e wordCode
  have ht := h.pull hp
  have hv := filterWithInput (test := fun x => accept (g x) (r x)) h.candidates_time
    (ht.accept_time hb)
  have hx := listHeadDWithInput (ht.choices_time hb) (const [])
  have hy := rest_time ht.axes hx hb
  exact mapWithInput (f := fun x B =>
    let X := left (g x) (r x) B
    (B,X,rest (g x) X B)) hv (hb.prod (hx.prod hy))

theorem entries_time (hg : ComputableInPolyTime g e wordCode)
    (hr : ComputableInPolyTime (fun x : P × Word × Word => r x.1 x.2.1 x.2.2)
      (encProd e (encProd wordCode wordCode)) encUnary) :
    ComputableInPolyTime (fun x => entries (g x) (r x)) e (encList entryCode) :=
  Fast.entries_time ⟨hg,hr⟩

end TTOrder.FlatBook
