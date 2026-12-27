module

public import TTOrder.Cost.Prepare.Catalogue
public import TTOrder.Cost.Queue.Keys

/-! The catalogue algorithm on words of axis numbers. Each intermediate
set is filtered from the given ground order. The only unbounded loop
carrying a set is reachability, with one round per axis. -/

@[expose] public section
namespace TTOrder.FlatBook
open Queue

abbrev Ask := Word → Word → ℕ
abbrev Entry := Word × Word × Word

def add (g : Word) (i : ℕ) (U : Word) :=
  g.filter fun j => decide (j = i) || decide (j ∈ U)

def diff (g U V : Word) :=
  g.filter fun j => decide (j ∈ U) && !decide (j ∈ V)

def rest (g U V : Word) :=
  g.filter fun j => !decide (j ∈ U) && !decide (j ∈ V)

def neg (g U : Word) :=
  g.filter fun j => !decide (j ∈ U)

def meets (U V : Word) := U.any fun i => decide (i ∈ V)

def contained (U V : Word) := U.all fun i => decide (i ∈ V)

def test (r : Ask) (U V : Word) := if meets U V then 0 else r U V

def cut (g : Word) (r : Ask) (U : Word) := r U (neg g U)

def free (L R : Word) (i : ℕ) := !decide (i ∈ L) && !decide (i ∈ R)

def edge (g : Word) (r : Ask) (L R : Word) (i j : ℕ) :=
  free L R i && free L R j && !decide (i = j) &&
    decide (test r L R < test r (add g i L) (add g j R))

def seed (g : Word) (r : Ask) (L R : Word) (i : ℕ) :=
  decide (i ∈ L) || (free L R i && decide (test r L R < test r L (add g i R)))

def step (g : Word) (f : ℕ → ℕ → Bool) (U : Word) :=
  g.filter fun j => decide (j ∈ U) || U.any fun i => f i j

def walk (g : Word) (f : ℕ → ℕ → Bool) (i : ℕ) :=
  g.foldl (fun U _ => step g f U) [i]

def raw (g : Word) (r : Ask) (i j : ℕ) (B : Word) :=
  g.filter fun b => g.any fun a =>
    (seed g r [i] [j] a || decide (a ∈ B)) &&
      decide (b ∈ walk g (edge g r [i] [j]) a)

def least (g : Word) (r : Ask) (i j : ℕ) (B : Word) :=
  let U := raw g r i j B
  if decide (i ∈ U) && !decide (j ∈ U) && contained B U && decide (cut g r U ≤ 2)
  then U else g

def side (g : Word) (r : Ask) (i j s : ℕ) :=
  g.filter fun a => decide ((least g r i j [a]).length ≤ s)

def candidates (g : Word) (r : Ask) :=
  (g.flatMap fun i => g.flatMap fun j =>
    (List.range (g.length+1)).map (side g r i j)).dedup

def crosses (g U B : Word) :=
  meets B U && meets B (neg g U) && meets (neg g B) U && meets (neg g B) (neg g U)

def clean (g : Word) (r : Ask) (B : Word) :=
  g.all fun i => g.all fun j => g.all fun a => !crosses g (least g r i j [a]) B

def valid (g : Word) (r : Ask) (B X : Word) :=
  let Y := rest g X B
  !decide (X = []) && !decide (Y = []) && decide (cut g r X ≤ 2) && decide (cut g r Y ≤ 2)

def choices (g : Word) (r : Ask) (B : Word) :=
  (g.flatMap fun i => g.map fun j => diff g (least g r i j B) B).filter (valid g r B)

def left (g : Word) (r : Ask) (B : Word) :=
  (choices g r B).headD []

def accept (g : Word) (r : Ask) (B : Word) :=
  !decide (B = []) && !decide (neg g B = []) && decide (cut g r B = 2)
    && clean g r B && !decide (choices g r B = [])

def entries (g : Word) (r : Ask) : List Entry :=
  ((candidates g r).filter (accept g r)).map fun B =>
    let X := left g r B
    (B,X,rest g X B)

end TTOrder.FlatBook
