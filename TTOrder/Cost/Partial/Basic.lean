module

public import TTOrder.Cost.Trace.Minor
public import TTOrder.Cost.Oracle.Threshold

/-! List implementation of a partial cut. An outside axis carries
a sum of j weighted coordinate vectors, shared by the minor. -/

@[expose] public section
namespace TTOrder.Partial

open Local RawBasis
variable {K : Type} [Field K] {j : ℕ}

abbrev Symbol (K : Type) := List ℕ × List K
abbrev Mode := Bool × Bool
abbrev Layer (K : Type) := Flat.Block K × Mode

noncomputable def weights (S : Finset K) (j : ℕ) : List (List K) :=
  (Finset.univ : Finset (Fin j → Option (↥S))).toList.map fun z =>
    List.ofFn fun a => ((z a).map Subtype.val).getD 0

noncomputable def choices (S : Finset K) (j m : ℕ) : List (Symbol K) :=
  (tuples j m).flatMap fun x => (weights S j).map fun l => (x,l)

def probe (j : ℕ) (mode : Mode) (z : Symbol K) (a b k : ℕ) : K :=
  if mode.1 then if decide (k = z.1.getD a 0) then 1 else 0
  else if mode.2 then if decide (k = z.1.getD b 0) then 1 else 0
  else ((List.range j).map fun i =>
    if decide (k = z.1.getD i 0) then z.2.getD i 0 else 0).sum

def factor (j : ℕ) (t : Layer K) (z : Symbol K) (a b x y : ℕ) : K :=
  ((List.range t.1.1).map fun k => probe j t.2 z a b k * coreAt t.1 k x y).sum

def productAt (t : Layer K) (z : Symbol K) (s : Perm j) (x y : List ℕ) : K :=
  ((List.finRange j).map fun b =>
    factor j t z (s b).val b.val (x.getD b.val 0) (y.getD b.val 0)).prod

noncomputable def act (t : Layer K) (z : Symbol K) (v : List K) (x : Key j) :=
  ((tuples j t.1.2.2.1).map fun y =>
    productAt t z x.1 x.2 y * RawBasis.read t.1.2.2.1 v (x.1,y)).sum

noncomputable def push (j : ℕ) (t : Layer K) (z : Symbol K) (v : List K) :=
  (keys j t.1.2.1).map (act t z v)

noncomputable def generate (S : Finset K) (j : ℕ) (t : Layer K) (A : Rows K) :=
  (choices S j t.1.1).flatMap fun z => A.map (push j t z)

noncomputable def step (S : Finset K) (j : ℕ) (t : Layer K) (A : Rows K) : Rows K :=
  RawBasis.select (generate S j t A) (keys j t.1.2.1).length

noncomputable def sweep (S : Finset K) (j : ℕ) (guard : Rows K → Rows K) (l : List (Layer K)) :=
  l.foldr (fun t A => guard (step S j t A)) (unitRows K j)

def layers (u : Flat.Data K) (l r : List ℕ) : List (Layer K) :=
  (List.range u.length).map fun i => (u.getD i default,decide (i ∈ l),decide (i ∈ r))

noncomputable def check [DecidableEq K] (S : Finset K) (j : ℕ) (guard : Rows K → Rows K)
    (u : Flat.Data K) (l r : List ℕ) : Bool :=
  (sweep S j guard (layers u l r)).all fun v => decide (signSum j v = 0)

end TTOrder.Partial
