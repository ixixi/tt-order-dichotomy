module

public import TTOrderMachine.FlatGrow.Witness

/-! Use the previously bounded reachability algorithm for each vertex
of the implication graph. Selecting maximal classes and removing
duplicates both run in polynomial time. -/

@[expose] public section
namespace TTOrder.FlatGrow
open Queue FlatBook Cslib.Encoding Turing.MultiTapeTM ComputableInPolyTime

variable {P : Type} {e : P ↪ List Bool} {g : P → Word} {r : P → Ask}
  {L R S : P → Word} {i j k : P → ℕ}

theorem reaches_time (h : Fast e g r)
    (hl : ComputableInPolyTime L e wordCode) (hr : ComputableInPolyTime R e wordCode)
    (hi : ComputableInPolyTime i e encUnary) (hj : ComputableInPolyTime j e encUnary) :
    ComputableInPolyTime (fun x => reaches (g x) (r x) (L x) (R x) (i x) (j x)) e encBool :=
  decide_mem ((h.graph hl hr).walk_time h.axes hi) hj

theorem forced_time (h : Fast e g r)
    (hl : ComputableInPolyTime L e wordCode) (hr : ComputableInPolyTime R e wordCode)
    (hi : ComputableInPolyTime i e encUnary) :
    ComputableInPolyTime (fun x => forced (g x) (r x) (L x) (R x) (i x)) e encBool := by
  have hp := fst e encUnary
  have hj := snd e encUnary
  have hs := (h.pull hp).seed_time (hl.comp hp) (hr.comp hp) hj
  have ht := reaches_time (h.pull hp) (hl.comp hp) (hr.comp hp) hj (hi.comp hp)
  exact anyWithInput (test := fun x j => seed (g x) (r x) (L x) (R x) j &&
    reaches (g x) (r x) (L x) (R x) j (i x)) h.axes (bool_and' hs ht)

theorem keep_time (h : Fast e g r)
    (hl : ComputableInPolyTime L e wordCode) (hr : ComputableInPolyTime R e wordCode)
    (hs : ComputableInPolyTime S e wordCode) (hi : ComputableInPolyTime i e encUnary) :
    ComputableInPolyTime (fun x => keep (g x) (r x) (L x) (R x) (S x) (i x)) e encBool := by
  have hp := fst e encUnary
  have hj := snd e encUnary
  have hv := reaches_time (h.pull hp) (hl.comp hp) (hr.comp hp) hj (hi.comp hp)
  have hw := reaches_time (h.pull hp) (hl.comp hp) (hr.comp hp) (hi.comp hp) hj
  have hx := allWithInput (test := fun x j => !reaches (g x) (r x) (L x) (R x) j (i x)
    || reaches (g x) (r x) (L x) (R x) (i x) j) hs (bool_or' (bool_not.comp hv) hw)
  exact bool_and' (bool_and' (decide_mem hs hi)
    (bool_not.comp (forced_time h hl hr hi))) hx

theorem part_time (h : Fast e g r)
    (hl : ComputableInPolyTime L e wordCode) (hr : ComputableInPolyTime R e wordCode)
    (hi : ComputableInPolyTime i e encUnary) :
    ComputableInPolyTime (fun x => part (g x) (r x) (L x) (R x) (i x)) e wordCode := by
  have hp := fst e encUnary
  have hj := snd e encUnary
  have hv := reaches_time (h.pull hp) (hl.comp hp) (hr.comp hp) hj (hi.comp hp)
  have hw := reaches_time (h.pull hp) (hl.comp hp) (hr.comp hp) (hi.comp hp) hj
  exact filterWithInput (test := fun x j => reaches (g x) (r x) (L x) (R x) j (i x)
    && reaches (g x) (r x) (L x) (R x) (i x) j) h.axes (bool_and' hv hw)

theorem family_time (h : Fast e g r)
    (hl : ComputableInPolyTime L e wordCode) (hr : ComputableInPolyTime R e wordCode)
    (hs : ComputableInPolyTime S e wordCode) :
    ComputableInPolyTime (fun x => family (g x) (r x) (L x) (R x) (S x)) e (encList wordCode) := by
  have hp := fst e encUnary
  have hi := snd e encUnary
  have hc := filterWithInput (test := fun x => keep (g x) (r x) (L x) (R x) (S x)) h.axes
    (keep_time (h.pull hp) (hl.comp hp) (hr.comp hp) (hs.comp hp) hi)
  exact dedup (mapWithInput (f := fun x => part (g x) (r x) (L x) (R x)) hc
    (part_time (h.pull hp) (hl.comp hp) (hr.comp hp) hi))

end TTOrder.FlatGrow
