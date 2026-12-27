module

public import TTOrder.Cost.FlatBook
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.EraseDupsBy
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Fold

/-! Multi-tape calculations on canonical keys, parameterized by the
machine that computes the capped partial ranks. -/

@[expose] public section
namespace TTOrder.FlatBook
open Queue Cslib.Encoding Turing.MultiTapeTM ComputableInPolyTime

abbrev wordCode := encList encUnary
abbrev entryCode := encProd wordCode (encProd wordCode wordCode)

structure Fast {P : Type} (e : P ↪ List Bool) (g : P → Word) (r : P → Ask) : Prop where
  axes : ComputableInPolyTime g e wordCode
  query : ComputableInPolyTime (fun x : P × Word × Word => r x.1 x.2.1 x.2.2)
    (encProd e (encProd wordCode wordCode)) encUnary

variable {P : Type} {e : P ↪ List Bool} {g : P → Word} {r : P → Ask}
  {L R B X : P → Word} {i j : P → ℕ}

theorem Fast.pull (h : Fast e g r) {X : Type} {a : X ↪ List Bool} {f : X → P}
    (hf : ComputableInPolyTime f a e) :
    Fast a (fun x => g (f x)) (fun x => r (f x)) := by
  exact ⟨h.axes.comp hf,h.query.comp ((hf.comp (fst _ _)).prod (snd _ _))⟩

theorem Fast.read (h : Fast e g r) (hL : ComputableInPolyTime L e wordCode)
    (hR : ComputableInPolyTime R e wordCode) :
    ComputableInPolyTime (fun x => r x (L x) (R x)) e encUnary :=
  h.query.comp (id'.prod (hL.prod hR))

theorem one_time (hi : ComputableInPolyTime i e encUnary) :
    ComputableInPolyTime (fun x => [i x]) e wordCode :=
  (cons encUnary).comp (hi.prod (const []))

theorem add_time (hg : ComputableInPolyTime g e wordCode)
    (hi : ComputableInPolyTime i e encUnary) (hL : ComputableInPolyTime L e wordCode) :
    ComputableInPolyTime (fun x => add (g x) (i x) (L x)) e wordCode := by
  have h := fst e encUnary
  have hj := snd e encUnary
  exact filterWithInput (test := fun x j => decide (j = i x) || decide (j ∈ L x)) hg
    (bool_or' (decide_eq' hj (hi.comp h)) (decide_mem (hL.comp h) hj))

theorem diff_time (hg : ComputableInPolyTime g e wordCode)
    (hL : ComputableInPolyTime L e wordCode) (hR : ComputableInPolyTime R e wordCode) :
    ComputableInPolyTime (fun x => diff (g x) (L x) (R x)) e wordCode := by
  have h := fst e encUnary
  have hj := snd e encUnary
  exact filterWithInput (test := fun x j => decide (j ∈ L x) && !decide (j ∈ R x)) hg
    (bool_and' (decide_mem (hL.comp h) hj) (bool_not.comp (decide_mem (hR.comp h) hj)))

theorem free_time (hL : ComputableInPolyTime L e wordCode)
    (hR : ComputableInPolyTime R e wordCode) (hi : ComputableInPolyTime i e encUnary) :
    ComputableInPolyTime (fun x => free (L x) (R x) (i x)) e encBool :=
  bool_and' (bool_not.comp (decide_mem hL hi)) (bool_not.comp (decide_mem hR hi))

theorem rest_time (hg : ComputableInPolyTime g e wordCode)
    (hL : ComputableInPolyTime L e wordCode) (hR : ComputableInPolyTime R e wordCode) :
    ComputableInPolyTime (fun x => rest (g x) (L x) (R x)) e wordCode :=
  filterWithInput (test := fun x => free (L x) (R x)) hg
    (free_time (hL.comp (fst _ _)) (hR.comp (fst _ _)) (snd _ _))

theorem neg_time (hg : ComputableInPolyTime g e wordCode)
    (hL : ComputableInPolyTime L e wordCode) :
    ComputableInPolyTime (fun x => neg (g x) (L x)) e wordCode :=
  filterWithInput (test := fun x j => !decide (j ∈ L x)) hg
    (bool_not.comp (decide_mem (hL.comp (fst _ _)) (snd _ _)))

theorem meets_time (hL : ComputableInPolyTime L e wordCode)
    (hR : ComputableInPolyTime R e wordCode) :
    ComputableInPolyTime (fun x => meets (L x) (R x)) e encBool :=
  anyWithInput (test := fun x j => decide (j ∈ R x)) hL
    (decide_mem (hR.comp (fst _ _)) (snd _ _))

theorem contained_time (hL : ComputableInPolyTime L e wordCode)
    (hR : ComputableInPolyTime R e wordCode) :
    ComputableInPolyTime (fun x => contained (L x) (R x)) e encBool :=
  allWithInput (test := fun x j => decide (j ∈ R x)) hL
    (decide_mem (hR.comp (fst _ _)) (snd _ _))

theorem Fast.test_time (h : Fast e g r) (hL : ComputableInPolyTime L e wordCode)
    (hR : ComputableInPolyTime R e wordCode) :
    ComputableInPolyTime (fun x => test (r x) (L x) (R x)) e encUnary :=
  ite' (meets_time hL hR) (const 0) (h.read hL hR)

theorem Fast.cut_time (h : Fast e g r) (hL : ComputableInPolyTime L e wordCode) :
    ComputableInPolyTime (fun x => cut (g x) (r x) (L x)) e encUnary :=
  h.read hL (neg_time h.axes hL)

end TTOrder.FlatBook
