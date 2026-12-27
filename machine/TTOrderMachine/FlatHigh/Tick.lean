module

public import TTOrderMachine.FlatHigh.Size

/-! Compile the scan and a single update of the inner iteration. -/

@[expose] public section
namespace TTOrder.FlatHigh
open Queue FlatBook Cslib.Encoding Turing.MultiTapeTM ComputableInPolyTime

structure Timed {P : Type} (e : P ↪ List Bool) (g : P → Word) (r : P → Word → ℕ) : Prop where
  axes : ComputableInPolyTime g e wordCode
  query : ComputableInPolyTime (fun x : P × Word => r x.1 x.2) (encProd e wordCode) encUnary

variable {P : Type} {e : P ↪ List Bool} {g J G U : P → Word} {r : P → Word → ℕ}
  {i n : P → ℕ} {s : P → State}

theorem Timed.pull (h : Timed e g r) {X : Type} {a : X ↪ List Bool} {f : X → P}
    (hf : ComputableInPolyTime f a e) :
    Timed a (fun x => g (f x)) (fun x => r (f x)) :=
  ⟨h.axes.comp hf,h.query.comp ((hf.comp (fst _ _)).prod (snd _ _))⟩

theorem Timed.read (h : Timed e g r) (hu : ComputableInPolyTime U e wordCode) :
    ComputableInPolyTime (fun x => r x (U x)) e encUnary :=
  h.query.comp (id'.prod hu)

theorem Timed.front_time (h : Timed e g r) (hg : ComputableInPolyTime G e wordCode)
    (hu : ComputableInPolyTime U e wordCode) (hi : ComputableInPolyTime i e encUnary) :
    ComputableInPolyTime (fun x => front (g x) (r x) (G x) (U x) (i x)) e encBool :=
  bool_and' (bool_and' (decide_mem hg hi) (bool_not.comp (decide_mem hu hi)))
    (decide_eq' (h.read (add_time h.axes hi hu)) (const 3))

theorem Timed.back_time (h : Timed e g r) (hg : ComputableInPolyTime G e wordCode)
    (hu : ComputableInPolyTime U e wordCode) (hi : ComputableInPolyTime i e encUnary) :
    ComputableInPolyTime (fun x => back (g x) (r x) (G x) (U x) (i x)) e encBool := by
  have ht := h.read (add_time h.axes hi hu)
  exact bool_and' (bool_and' (bool_and' (decide_mem hg hi) (bool_not.comp (decide_mem hu hi)))
    (bool_not.comp (decide_eq' ht (const 3)))) (unary_le' ht (const 4))

theorem Timed.moves_time (h : Timed e g r) (hg : ComputableInPolyTime G e wordCode)
    (hu : ComputableInPolyTime U e wordCode) :
    ComputableInPolyTime (fun x => moves (g x) (r x) (G x) (U x)) e wordCode := by
  have hp := fst e encUnary
  have hi := snd e encUnary
  have hf := filterWithInput (test := fun x => front (g x) (r x) (G x) (U x)) h.axes
    ((h.pull hp).front_time (hg.comp hp) (hu.comp hp) hi)
  have hb := filterWithInput (test := fun x => back (g x) (r x) (G x) (U x)) h.axes
    ((h.pull hp).back_time (hg.comp hp) (hu.comp hp) hi)
  exact (listAppend encUnary).comp (hf.prod ((listReverse encUnary).comp hb))

theorem Timed.done_time (h : Timed e g r) (hg : ComputableInPolyTime G e wordCode)
    (hu : ComputableInPolyTime U e wordCode) :
    ComputableInPolyTime (fun x => done (r x) (G x) (U x)) e encBool :=
  bool_or' (decide_eq' hu hg) (decide_eq' (h.read hu) (const 3))

theorem Timed.tick_time (h : Timed e g r) (hg : ComputableInPolyTime G e wordCode)
    (hs : ComputableInPolyTime s e stateCode) :
    ComputableInPolyTime (fun x => tick (g x) (r x) (G x) (s x)) e stateCode := by
  have hm := h.moves_time hg hs.snd'
  have hi := listHeadDWithInput hm (const 0)
  have hw := (listAppend encUnary).comp (hs.fst'.prod (one_time hi))
  exact ite' (bool_or' (h.done_time hg hs.snd') (decide_eq' hm (const [])))
    hs (hw.prod (add_time h.axes hi hs.snd'))

theorem tickBudget_time (hg : ComputableInPolyTime g e wordCode) :
    ComputableInPolyTime (fun x => tickBudget (g x)) e encUnary := by
  have he : ComputableInPolyTime (fun u => wordCode u) wordCode encBits := of_eq fun _ => rfl
  exact unary_mul' (const 3) (length_bits.comp (he.comp hg))

theorem phaseBudget_time (hg : ComputableInPolyTime g e wordCode) :
    ComputableInPolyTime (fun x => phaseBudget (g x)) e encUnary := by
  have hb := tickBudget_time hg
  have hn := unary_sub' ((length encUnary).comp hg) (const 1)
  exact unary_add' (unary_add' (const 1) hb) (unary_mul' hn hb)

end TTOrder.FlatHigh
