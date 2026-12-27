module

public import TTOrder.Cost.FlatBook
public import TTOrder.Cost.Queue.Store
public import TTOrder.Upper.High

/-! High-interval search with two nested iterations on pairs of words.
The first word stores the chosen moves in order. The second stores the
current cut in ground order. Failed phases leave the pair unchanged. -/

@[expose] public section
namespace TTOrder.FlatHigh
open Queue FlatBook

abbrev State := Word × Word

def repeatStep (f : State → State) : ℕ → State → State
  | 0,s => s
  | n+1,s => repeatStep f n (f s)

def front (g : Word) (r : Word → ℕ) (G P : Word) (x : ℕ) :=
  decide (x ∈ G) && !decide (x ∈ P) && decide (r (add g x P) = 3)

def back (g : Word) (r : Word → ℕ) (G P : Word) (x : ℕ) :=
  decide (x ∈ G) && !decide (x ∈ P) && !decide (r (add g x P) = 3) &&
    decide (r (add g x P) ≤ 4)

def moves (g : Word) (r : Word → ℕ) (G P : Word) :=
  g.filter (front g r G P) ++ (g.filter (back g r G P)).reverse

def done (r : Word → ℕ) (G P : Word) := decide (P = G) || decide (r P = 3)

def tick (g : Word) (r : Word → ℕ) (G : Word) (s : State) : State :=
  let xs := moves g r G s.2
  if done r G s.2 || decide (xs = []) then s else
    let i := xs.headD 0
    (s.1 ++ [i],add g i s.2)

def through (g : Word) (r : Word → ℕ) (G : Word) (n : ℕ) (s : State) : List State :=
  let t := repeatStep (tick g r G) n s
  if done r G t.2 then [t] else []

def trial (g : Word) (r : Word → ℕ) (G P : Word) (x : ℕ) :=
  through g r G (g.length-1) ([x],add g x P)

def attempts (g : Word) (r : Word → ℕ) (G P : Word) :=
  (moves g r G P).flatMap (trial g r G P)

def phase (g : Word) (r : Word → ℕ) (G : Word) (s : State) : State :=
  if decide (s.2 = G) then s else
    let t := (attempts g r G s.2).headD ([],s.2)
    (s.1 ++ t.1,t.2)

def phases (g : Word) (r : Word → ℕ) (G : Word) (n : ℕ) (s : State) : Batch :=
  let t := repeatStep (phase g r G) n s
  if decide (t.2 = G) then [t.1] else []

def solve (g : Word) (r : Word → ℕ) (J G : Word) : Batch :=
  if contained J G && decide (r J ≤ 4) then phases g r G g.length ([],J) else []

theorem repeat_fixed {f : State → State} {s : State} (h : f s = s) (n : ℕ) :
    repeatStep f n s = s := by
  induction n with
  | zero => rfl
  | succ n ih => rw [repeatStep,h,ih]

end TTOrder.FlatHigh
