module

public import TTOrderMachine.FlatHigh.Tick

/-! Both loops compile to polynomial-time multi-tape computations by
the explicit additive growth bounds on the encoded state. -/

@[expose] public section
namespace TTOrder.FlatHigh
open Queue FlatBook Cslib.Encoding Turing.MultiTapeTM ComputableInPolyTime

variable {P : Type} {e : P ↪ List Bool} {g J G U : P → Word} {r : P → Word → ℕ}
  {i n : P → ℕ} {s : P → State}

theorem repeat_time {b : P → ℕ} {f : P → State → State}
    (hn : ComputableInPolyTime n e encUnary) (hs : ComputableInPolyTime s e stateCode)
    (hf : ComputableInPolyTime (fun p : P × State => f p.1 p.2) (encProd e stateCode) stateCode)
    (hb : ComputableInPolyTime b e encUnary)
    (hsize : ∀ x a, (stateCode (f x a)).length ≤ (stateCode a).length + b x) :
    ComputableInPolyTime (fun x => repeatStep (f x) (n x) (s x)) e stateCode := by
  have hi := foldlWith_of_bounded_growth (encA := encUnary) (step := fun x a _ => f x a)
    id' (range.comp hn) hs (hf.comp (fst _ _)) hb.polyBounded (fun x a _ _ => hsize x a)
  have he (x : P) (a : State) (l : List ℕ) : repeatStep (f x) l.length a =
      l.foldl (fun u _ => f x u) a := by
    induction l generalizing a with
    | nil => rfl
    | cons i l ih => rw [List.length_cons,repeatStep,List.foldl_cons,ih]
  apply hi.of_enc_eq
  intro x
  have h := he x (s x) (List.range (n x))
  rw [List.length_range] at h
  exact congrArg stateCode h

theorem Timed.through_time (h : Timed e g r) (hg : ComputableInPolyTime G e wordCode)
    (hn : ComputableInPolyTime n e encUnary) (hs : ComputableInPolyTime s e stateCode) :
    ComputableInPolyTime (fun x => through (g x) (r x) (G x) (n x) (s x)) e
      (encList stateCode) := by
  have hp := fst e stateCode
  have ht := repeat_time (f := fun x => tick (g x) (r x) (G x)) hn hs
    ((h.pull hp).tick_time (hg.comp hp) (snd e stateCode)) (tickBudget_time h.axes)
    (fun x => tick_size (g x) (r x) (G x))
  exact ite' (h.done_time hg ht.snd') ((cons stateCode).comp (ht.prod (const []))) (const [])

theorem Timed.trial_time (h : Timed e g r) (hg : ComputableInPolyTime G e wordCode)
    (hu : ComputableInPolyTime U e wordCode) (hi : ComputableInPolyTime i e encUnary) :
    ComputableInPolyTime (fun x => trial (g x) (r x) (G x) (U x) (i x)) e
      (encList stateCode) := by
  have hn := unary_sub' ((length encUnary).comp h.axes) (const 1)
  exact h.through_time hg hn ((one_time hi).prod (add_time h.axes hi hu))

theorem Timed.phase_time (h : Timed e g r) (hg : ComputableInPolyTime G e wordCode)
    (hs : ComputableInPolyTime s e stateCode) :
    ComputableInPolyTime (fun x => phase (g x) (r x) (G x) (s x)) e stateCode := by
  have hp := fst e encUnary
  have ht := flatMapWithInput (f := fun x => trial (g x) (r x) (G x) (s x).2)
    (h.moves_time hg hs.snd')
    ((h.pull hp).trial_time (hg.comp hp) (hs.snd'.comp hp) (snd e encUnary))
  have ha := listHeadDWithInput ht ((const []).prod hs.snd')
  have hw := (listAppend encUnary).comp (hs.fst'.prod ha.fst')
  exact ite' (decide_eq' hs.snd' hg) hs (hw.prod ha.snd')

theorem Timed.phases_time (h : Timed e g r) (hg : ComputableInPolyTime G e wordCode)
    (hn : ComputableInPolyTime n e encUnary) (hs : ComputableInPolyTime s e stateCode) :
    ComputableInPolyTime (fun x => phases (g x) (r x) (G x) (n x) (s x)) e
      (encList wordCode) := by
  have hp := fst e stateCode
  have ht := repeat_time (f := fun x => phase (g x) (r x) (G x)) hn hs
    ((h.pull hp).phase_time (hg.comp hp) (snd e stateCode)) (phaseBudget_time h.axes)
    (fun x => phase_size (g x) (r x) (G x))
  exact ite' (decide_eq' ht.snd' hg) ((cons wordCode).comp (ht.fst'.prod (const []))) (const [])

theorem solve_time (hg : ComputableInPolyTime g e wordCode)
    (hr : ComputableInPolyTime (fun x : P × Word => r x.1 x.2) (encProd e wordCode) encUnary)
    (hj : ComputableInPolyTime J e wordCode) (ht : ComputableInPolyTime G e wordCode) :
    ComputableInPolyTime (fun x => solve (g x) (r x) (J x) (G x)) e (encList wordCode) := by
  have h : Timed e g r := ⟨hg,hr⟩
  have hv := h.phases_time ht ((length encUnary).comp hg) ((const []).prod hj)
  exact ite' (bool_and' (contained_time hj ht) (unary_le' (h.read hj) (const 4))) hv (const [])

end TTOrder.FlatHigh
