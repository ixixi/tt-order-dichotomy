module

public import TTOrder.Cost.FlatGrow
public import TTOrderMachine.FlatBook

/-! The unary input may ask for many rounds. The rank-four machine
only uses the first three, so its computation is a finite composition. -/

@[expose] public section
namespace TTOrder.FlatGrow
open Queue FlatBook Cslib.Encoding Turing.MultiTapeTM ComputableInPolyTime

abbrev pairCode := encProd wordCode wordCode

variable {P : Type} {e : P ↪ List Bool} {g : P → Word} {r : P → Ask}
  {L R S : P → Word} {i j k : P → ℕ}

theorem picks_time (hg : ComputableInPolyTime g e wordCode)
    (hs : ComputableInPolyTime S e wordCode) (hl : ComputableInPolyTime L e wordCode) :
    ComputableInPolyTime (fun x => picks (g x) (S x) (L x)) e (encList wordCode) := by
  have hp := fst e encUnary
  have hm := mapWithInput (f := fun x i => add (g x) i (L x)) hs
    (add_time (hg.comp hp) (snd e encUnary) (hl.comp hp))
  exact (cons wordCode).comp (hl.prod hm)

theorem product_time {U V : P → Batch}
    (hu : ComputableInPolyTime U e (encList wordCode))
    (hv : ComputableInPolyTime V e (encList wordCode)) :
    ComputableInPolyTime (fun x => U x ×ˢ V x) e (encList pairCode) := by
  have hp := fst e wordCode
  have hl := snd e wordCode
  have hm := mapWithInput (f := fun (p : P × Word) => Prod.mk p.2) (hv.comp hp)
    ((hl.comp (fst _ _)).prod (snd _ _))
  exact flatMapWithInput (f := fun x u => (V x).map (Prod.mk u)) hu hm

theorem extensions_time (hg : ComputableInPolyTime g e wordCode)
    (hs : ComputableInPolyTime S e wordCode) (hl : ComputableInPolyTime L e wordCode)
    (hr : ComputableInPolyTime R e wordCode) :
    ComputableInPolyTime (fun x => extensions (g x) (S x) (L x) (R x)) e (encList pairCode) :=
  product_time (picks_time hg hs hl) (picks_time hg (neg_time hg hs) hr)

theorem advance_time (h : Fast e g r)
    (hs : ComputableInPolyTime S e wordCode) (hl : ComputableInPolyTime L e wordCode)
    (hr : ComputableInPolyTime R e wordCode) :
    ComputableInPolyTime (fun x => advance (g x) (r x) (S x) (L x) (R x)) e pairCode := by
  have hp := fst e pairCode
  have hq := snd e pairCode
  have hc := extensions_time h.axes hs hl hr
  have ht := unary_lt' ((h.test_time hl hr).comp hp)
    ((h.pull hp).test_time hq.fst' hq.snd')
  have hf := filterWithInput (test := fun x (p : Pair) =>
    decide (test (r x) (L x) (R x) < test (r x) p.1 p.2)) hc ht
  exact listHeadDWithInput hf (hl.prod hr)

theorem rounds_time (h : Fast e g r)
    (hs : ComputableInPolyTime S e wordCode) (t : ℕ) (hl : ComputableInPolyTime L e wordCode)
    (hr : ComputableInPolyTime R e wordCode) :
    ComputableInPolyTime (fun x => rounds (g x) (r x) (S x) t (L x) (R x)) e pairCode := by
  induction t generalizing L R with
  | zero => exact hl.prod hr
  | succ t ih =>
    have hp := advance_time h hs hl hr
    exact ih hp.fst' hp.snd'

theorem grow_time (h : Fast e g r)
    (hs : ComputableInPolyTime S e wordCode) (hk : ComputableInPolyTime k e encUnary)
    (hl : ComputableInPolyTime L e wordCode) (hr : ComputableInPolyTime R e wordCode) :
    ComputableInPolyTime (fun x => grow (g x) (r x) (S x) (k x) (L x) (R x)) e pairCode := by
  have hu (t : ℕ) := rounds_time h hs t hl hr
  have ht := ite' (decide_eq' hk (const 0)) (hu 0)
    (ite' (decide_eq' hk (const 1)) (hu 1) (ite' (decide_eq' hk (const 2)) (hu 2) (hu 3)))
  apply ht.of_enc_eq
  intro x
  simp only [decide_eq_true_eq,grow]
  split_ifs with h0 h1 h2
  · rw [h0]; rfl
  · rw [h1]; rfl
  · rw [h2]; rfl
  · rw [min_eq_right (show 3 ≤ k x by omega)]

end TTOrder.FlatGrow
