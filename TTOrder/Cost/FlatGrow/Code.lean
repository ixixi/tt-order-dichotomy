module

public import TTOrder.Cost.FlatBook

/-! Greedy construction and use of a cut witness. The first improving
pair in the fixed ground order is accepted in each round. -/

@[expose] public section
namespace TTOrder.FlatGrow
open Queue FlatBook

abbrev Pair := Word × Word

def picks (g S L : Word) := L :: S.map (fun i => add g i L)

def extensions (g S L R : Word) := picks g S L ×ˢ picks g (neg g S) R

def improving (g : Word) (r : Ask) (S L R : Word) :=
  (extensions g S L R).filter fun p => decide (test r L R < test r p.1 p.2)

def advance (g : Word) (r : Ask) (S L R : Word) : Pair :=
  (improving g r S L R).headD (L,R)

def rounds (g : Word) (r : Ask) (S : Word) : ℕ → Word → Word → Pair
  | 0,L,R => (L,R)
  | k+1,L,R =>
    let p := advance g r S L R
    rounds g r S k p.1 p.2

def grow (g : Word) (r : Ask) (S : Word) (k : ℕ) (L R : Word) :=
  rounds g r S (min k 3) L R

def paths (g : Word) (r : Ask) (L R : Word) :=
  walk g (edge g r L R)

def reaches (g : Word) (r : Ask) (L R : Word) (i j : ℕ) :=
  decide (j ∈ paths g r L R i)

def forced (g : Word) (r : Ask) (L R : Word) (i : ℕ) :=
  g.any fun j => seed g r L R j && reaches g r L R j i

def keep (g : Word) (r : Ask) (L R S : Word) (i : ℕ) :=
  decide (i ∈ S) && !forced g r L R i &&
    S.all fun j => !reaches g r L R j i || reaches g r L R i j

def part (g : Word) (r : Ask) (L R : Word) (i : ℕ) :=
  g.filter fun j => reaches g r L R j i && reaches g r L R i j

def family (g : Word) (r : Ask) (L R S : Word) : Batch :=
  ((g.filter (keep g r L R S)).map (part g r L R)).dedup

end TTOrder.FlatGrow
