module

public import TTOrder.Cost.Fixed.Test

/-! A list of positions in the proposed order marks each prefix in the
original train. The checker reads only the letters and natural numbers. -/

@[expose] public section
namespace TTOrder.Fixed

variable {D W : ℕ}

def mark (u : List (Letter D W)) (s : List ℕ) : List (Letter D W × Bool) :=
  (List.range u.length).map fun i => (u.getD i default, decide (i ∈ s))

def valid (d : ℕ) (p : List ℕ) : Bool :=
  decide (p.length = d) && (List.range d).all fun i => decide (i ∈ p)

noncomputable def eligible (K : Type) [Field K] (b : ℕ) [NeZero W]
    (u : List (Letter D W)) (p : List ℕ) : Bool :=
  decide (14 < u.length) && test K (b+1) (mark u (List.range 14)) && valid u.length p &&
    (List.range (u.length+1)).all (fun t => !(test K (b+1) (mark u (p.take t))))

end TTOrder.Fixed
