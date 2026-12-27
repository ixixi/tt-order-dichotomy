module

public import TTOrderMachine.FlatBook.Keys

/-! Parallel expansion of a set of reached vertices. On every input,
the whole accumulator after a step is a sublist of the ground word. -/

@[expose] public section
namespace TTOrder.FlatBook
open Queue Cslib.Encoding Turing.MultiTapeTM ComputableInPolyTime

variable {P : Type} {e : P ↪ List Bool} {g : P → Word} {r : P → Ask}
  {L R B X : P → Word} {i j : P → ℕ}

theorem Fast.edge_time (h : Fast e g r) (hL : ComputableInPolyTime L e wordCode)
    (hR : ComputableInPolyTime R e wordCode) (hi : ComputableInPolyTime i e encUnary)
    (hj : ComputableInPolyTime j e encUnary) :
    ComputableInPolyTime (fun x => edge (g x) (r x) (L x) (R x) (i x) (j x)) e encBool :=
  bool_and' (bool_and' (bool_and' (free_time hL hR hi) (free_time hL hR hj))
    (bool_not.comp (decide_eq' hi hj))) (unary_lt' (h.test_time hL hR)
      (h.test_time (add_time h.axes hi hL) (add_time h.axes hj hR)))

theorem Fast.seed_time (h : Fast e g r) (hL : ComputableInPolyTime L e wordCode)
    (hR : ComputableInPolyTime R e wordCode) (hi : ComputableInPolyTime i e encUnary) :
    ComputableInPolyTime (fun x => seed (g x) (r x) (L x) (R x) (i x)) e encBool :=
  bool_or' (decide_mem hL hi) (bool_and' (free_time hL hR hi)
    (unary_lt' (h.test_time hL hR) (h.test_time hL (add_time h.axes hi hR))))

variable {f : P → ℕ → ℕ → Bool}

def FastGraph {P : Type} (e : P ↪ List Bool) (f : P → ℕ → ℕ → Bool) :=
  ComputableInPolyTime (fun x : P × ℕ × ℕ => f x.1 x.2.1 x.2.2)
    (encProd e (encProd encUnary encUnary)) encBool

theorem FastGraph.pull (h : FastGraph e f) {X : Type} {a : X ↪ List Bool} {u : X → P}
    (hu : ComputableInPolyTime u a e) : FastGraph a (fun x => f (u x)) := by
  unfold FastGraph at *
  exact h.comp ((hu.comp (fst _ _)).prod (snd _ _))

theorem FastGraph.step_time (h : FastGraph e f) (hg : ComputableInPolyTime g e wordCode)
    (hX : ComputableInPolyTime X e wordCode) :
    ComputableInPolyTime (fun x => step (g x) (f x) (X x)) e wordCode := by
  have hp := fst e encUnary
  have hj := snd e encUnary
  have hq := fst (encProd e encUnary) encUnary
  have hi := snd (encProd e encUnary) encUnary
  unfold FastGraph at h
  have ht := anyWithInput (test := fun (p : P × ℕ) i => f p.1 i p.2) (hX.comp hp)
    (h.comp ((hp.comp hq).prod (hi.prod (hj.comp hq))))
  exact filterWithInput (test := fun x j => decide (j ∈ X x) || (X x).any fun i => f x i j)
    hg (bool_or' (decide_mem (hX.comp hp) hj) ht)

theorem FastGraph.walk_time (h : FastGraph e f) (hg : ComputableInPolyTime g e wordCode)
    (hi : ComputableInPolyTime i e encUnary) :
    ComputableInPolyTime (fun x => walk (g x) (f x) (i x)) e wordCode := by
  have hp := fst e wordCode
  have hs := (h.pull hp).step_time (hg.comp hp) (snd e wordCode)
  have he : ComputableInPolyTime (fun u => wordCode u) wordCode encBits := of_eq fun _ => rfl
  have hb := (length_bits.comp (he.comp hg)).polyBounded
  refine foldlWith_of_bounded_growth (encA := encUnary)
    (step := fun x a _ => step (g x) (f x) a) id' hg (one_time hi)
    (hs.comp (fst _ _)) hb ?_
  intro x a _ _
  exact (length_encList_sublist encUnary List.filter_sublist).trans (Nat.le_add_left ..)

theorem Fast.graph (h : Fast e g r) (hL : ComputableInPolyTime L e wordCode)
    (hR : ComputableInPolyTime R e wordCode) :
    FastGraph e (fun x => edge (g x) (r x) (L x) (R x)) := by
  have hp := fst e (encProd encUnary encUnary)
  have hv := snd e (encProd encUnary encUnary)
  exact (h.pull hp).edge_time (hL.comp hp) (hR.comp hp) hv.fst' hv.snd'

end TTOrder.FlatBook
