module

public import TTOrder.Cost.Trace.Minor
public import TTOrder.Cost.FlatSolve
public import TTOrder.Cost.Recover.Output

/-! Parallel access to the individual output cores. The kth core
requires only the cuts immediately before and after that axis.
The boundary frames use an empty list, read as zeros. -/

@[expose] public section
namespace TTOrder.FlatBuild

open Labelled

abbrev Path := List ℕ
abbrev Mark := ℕ × Label
abbrev Finder := Path → Mark
abbrev Value (K : Type) := Path → K

variable {K : Type} [Field K]

def atPos (L : Label) (t i : ℕ) : ℕ := (L.getD i []).getD t 0

def cross (d : ℕ) (J : Path) (L : Label) (t a : ℕ) : Path :=
  (List.range d).map fun i => atPos L (if decide (i ∈ J) then t else a) i

def joinAt (d : ℕ) (J : Path) (i : ℕ) (L R : Label) (x t a : ℕ) : Path :=
  (List.range d).map fun k =>
    if decide (k ∈ J) then atPos L t k else if decide (k = i) then x else atPos R a k

def table (eval : Value K) (d : ℕ) (J : Path) (R : Mark) : List (List K) :=
  (List.range R.1).map fun a => (List.range R.1).map fun t => eval (cross d J R.2 t a)

def component (eval : Value K) (b d : ℕ) (J : Path) (i : ℕ) (L R : Mark)
    (last : Bool) (x t k : ℕ) : K :=
  let rhs := fun a => eval (joinAt d J i L.2 R.2 x t a)
  if last then rhs 0 else
    FlatSolve.solve b R.1 (table eval d (i::J) R) ((List.range R.1).map rhs) k

def make (m p q : ℕ) (f : ℕ → ℕ → ℕ → K) : Flat.Block K :=
  (m,p,q,(List.range (m*p*q)).map fun k => f (k/q/p) (k/q%p) (k%q))

def core (eval : Value K) (find : Finder) (b : ℕ) (dims v : Path) (zero : Bool)
    (s : ℕ) : Flat.Block K :=
  let i := v.getD s 0
  let m := dims.getD i 0
  if zero then make m 1 1 (fun _ _ _ => 0)
  else
    let J := v.take s
    let last := decide (s+1 = v.length)
    let L := if decide (s = 0) then (1,[]) else find J
    let R := if last then (1,[]) else find (J ++ [i])
    make m L.1 R.1 (component eval b dims.length J i L R last)

def run (eval : Value K) (find : Finder) (b : ℕ) (dims v : Path) : Flat.Data K :=
  (List.range v.length).map (core eval find b dims v (decide ((find []).1 = 0)))

end TTOrder.FlatBuild
