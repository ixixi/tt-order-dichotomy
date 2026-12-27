module

public import TTOrder.Cost.RawBasis.Move

/-! Right-to-left traversal of the lifted chain. The guard is applied at
each step, so it can bound retained storage on malformed inputs too. -/

@[expose] public section
namespace TTOrder.RawBasis

open Local
variable {K : Type} [Field K]

abbrev Rows (K : Type) := List (List K)
abbrev Tile (K : Type) := Flat.Block K × Bool

noncomputable def extend (j : ℕ) (t : Tile K) (A : Rows K) :=
  (tuples j t.1.1).flatMap fun z => A.map (push j t.1 t.2 z)

noncomputable def step (j : ℕ) (t : Tile K) (A : Rows K) : Rows K :=
  select (extend j t A) (keys j t.1.2.1).length

noncomputable def unitRows (K : Type) [Field K] (j : ℕ) : Rows K :=
  [(keys j 1).map fun _ => 1]

noncomputable def scan (j : ℕ) (guard : Rows K → Rows K) (l : List (Tile K)) :=
  l.foldr (fun t A => guard (step j t A)) (unitRows K j)

noncomputable def signSum (j : ℕ) (v : List K) :=
  ((perms j).map fun s =>
    (↑(↑(Equiv.Perm.sign s) : ℤ) : K) * read 1 v (s,List.replicate j 0)).sum

def tiles (u : Flat.Data K) (s : List ℕ) : List (Tile K) :=
  (List.range u.length).map fun i => (u.getD i default,decide (i ∈ s))

noncomputable def passes [DecidableEq K] (j : ℕ) (guard : Rows K → Rows K)
    (u : Flat.Data K) (s : List ℕ) : Bool :=
  (scan j guard (tiles u s)).all fun v => decide (signSum j v = 0)

end TTOrder.RawBasis
