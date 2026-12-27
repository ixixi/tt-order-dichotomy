module

public import TTOrderMachine.FlatBook.Reach

/-! Polynomial time for the anchored cut survey. The table can be
recomputed where needed since the nesting depth is fixed. -/

@[expose] public section
namespace TTOrder.FlatBook
open Queue Cslib.Encoding Turing.MultiTapeTM ComputableInPolyTime

variable {P : Type} {e : P ↪ List Bool} {g : P → Word} {r : P → Ask}
  {L R B X : P → Word} {i j : P → ℕ}

theorem Fast.raw_time (h : Fast e g r) (hi : ComputableInPolyTime i e encUnary)
    (hj : ComputableInPolyTime j e encUnary) (hb : ComputableInPolyTime B e wordCode) :
    ComputableInPolyTime (fun x => raw (g x) (r x) (i x) (j x) (B x)) e wordCode := by
  have hp := fst e encUnary
  have hq := fst (encProd e encUnary) encUnary
  have hu := hp.comp hq
  have ha := snd (encProd e encUnary) encUnary
  have ht := h.pull hu
  have hl := one_time (hi.comp hu)
  have hr := one_time (hj.comp hu)
  have hw := (ht.graph hl hr).walk_time ht.axes ha
  have hx := bool_and' (bool_or' (ht.seed_time hl hr ha) (decide_mem (hb.comp hu) ha))
    (decide_mem hw ((snd e encUnary).comp hq))
  have hv := anyWithInput (test := fun (p : P × ℕ) a =>
      (seed (g p.1) (r p.1) [i p.1] [j p.1] a || decide (a ∈ B p.1)) &&
        decide (p.2 ∈ walk (g p.1) (edge (g p.1) (r p.1) [i p.1] [j p.1]) a))
    (h.axes.comp hp) hx
  exact filterWithInput (test := fun x b => (g x).any fun a =>
    (seed (g x) (r x) [i x] [j x] a || decide (a ∈ B x)) &&
      decide (b ∈ walk (g x) (edge (g x) (r x) [i x] [j x]) a)) h.axes hv

theorem Fast.least_time (h : Fast e g r) (hi : ComputableInPolyTime i e encUnary)
    (hj : ComputableInPolyTime j e encUnary) (hb : ComputableInPolyTime B e wordCode) :
    ComputableInPolyTime (fun x => least (g x) (r x) (i x) (j x) (B x)) e wordCode := by
  have hu := h.raw_time hi hj hb
  exact ite' (bool_and' (bool_and' (bool_and' (decide_mem hu hi)
    (bool_not.comp (decide_mem hu hj))) (contained_time hb hu))
      (unary_le' (h.cut_time hu) (const 2))) hu h.axes

theorem Fast.side_time (h : Fast e g r) (hi : ComputableInPolyTime i e encUnary)
    (hj : ComputableInPolyTime j e encUnary) {s : P → ℕ}
    (hs : ComputableInPolyTime s e encUnary) :
    ComputableInPolyTime (fun x => side (g x) (r x) (i x) (j x) (s x)) e wordCode := by
  have hp := fst e encUnary
  have hc := (h.pull hp).least_time (hi.comp hp) (hj.comp hp) (one_time (snd e encUnary))
  exact filterWithInput (test := fun x a =>
      decide ((least (g x) (r x) (i x) (j x) [a]).length ≤ s x))
    h.axes (unary_le' ((length encUnary).comp hc) (hs.comp hp))

theorem Fast.candidates_time (h : Fast e g r) :
    ComputableInPolyTime (fun x => candidates (g x) (r x)) e (encList wordCode) := by
  have hp := fst e encUnary
  have hi := snd e encUnary
  have hq := fst (encProd e encUnary) encUnary
  have hj := snd (encProd e encUnary) encUnary
  have ht := fst (encProd (encProd e encUnary) encUnary) encUnary
  have hs := snd (encProd (encProd e encUnary) encUnary) encUnary
  have hu := hp.comp hq
  have hc := (h.pull (hu.comp ht)).side_time ((hi.comp hq).comp ht) (hj.comp ht) hs
  have hz := range.comp (unary_succ.comp ((length encUnary).comp (h.axes.comp hu)))
  have ha := mapWithInput (f := fun (x : (P × ℕ) × ℕ) =>
    side (g x.1.1) (r x.1.1) x.1.2 x.2) hz hc
  have hb := flatMapWithInput (f := fun (x : P × ℕ) j =>
    (List.range ((g x.1).length+1)).map (side (g x.1) (r x.1) x.2 j)) (h.axes.comp hp) ha
  exact dedup (flatMapWithInput (f := fun x i => (g x).flatMap fun j =>
    (List.range ((g x).length+1)).map (side (g x) (r x) i j)) h.axes hb)

end TTOrder.FlatBook
