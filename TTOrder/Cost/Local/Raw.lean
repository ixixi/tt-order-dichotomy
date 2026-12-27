module

public import TTOrder.Cost.Local.Tuple

/-! An unchecked frame consists of a unary row count and two association
lists. Only entries read by the verifier matter. In particular, neither
lists without duplicate keys nor canonical order of the keys are required. -/

@[expose] public section
namespace TTOrder.Local

open Flat
abbrev Perm (j : ℕ) := Equiv.Perm (Fin j)
abbrev RKey (j : ℕ) := ℕ × Perm j × List ℕ
abbrev CKey := List ℕ × ℕ × ℕ
abbrev Raw (K : Type) (j : ℕ) := ℕ × List (RKey j × K) × List (CKey × K)

variable {K : Type} [Field K] {j : ℕ}
noncomputable def perms (j : ℕ) : List (Perm j) := Finset.univ.toList

def fetch {X : Type} [DecidableEq X] (l : List (X × K)) (x : X) : K :=
  ((l.filter (fun a => decide (a.1 = x))).map Prod.snd).getD 0 0

def row (A : Raw K j) (a : ℕ) (s : Perm j) (x : List ℕ) : K :=
  fetch A.2.1 (a,s,x)

def coeff (A : Raw K j) (z : List ℕ) (a i : ℕ) : K :=
  fetch A.2.2 (z,a,i)

def readFrame (p : ℕ) (A : Raw K j) : Frame K j p :=
  ⟨A.1,fun a x => row A a.val x.1 (key x.2)⟩

def coreAt (g : Flat.Block K) (x a b : ℕ) : K :=
  g.2.2.2.getD ((x*g.2.1+a)*g.2.2.1+b) 0

def product (g : Flat.Block K) (l : Bool) (z : List ℕ) (s : Perm j)
    (x y : List ℕ) : K :=
  ((List.finRange j).map fun i =>
    coreAt g (z.getD (if l then (s i).val else i.val) 0) (x.getD i.val 0) (y.getD i.val 0)).prod

def lhs (A : Raw K j) (z : List ℕ) (a : ℕ) (s : Perm j) (x : List ℕ) : K :=
  ((List.range A.1).map fun i => coeff A z a i * row A i s x).sum

def rhs (B : Raw K j) (g : Flat.Block K) (l : Bool) (z : List ℕ) (a : ℕ) (s : Perm j)
    (x : List ℕ) : K :=
  ((tuples j g.2.2.1).map fun y => product g l z s x y * row B a s y).sum

noncomputable def signed (A : Raw K j) (a : ℕ) : K :=
  ((perms j).map fun s =>
    (↑(↑(Equiv.Perm.sign s) : ℤ) : K) * row A a s (List.replicate j 0)).sum

variable [DecidableEq K]

noncomputable def initial (A : Raw K j) : Bool :=
  (List.range A.1).all fun a => decide (signed A a = 0)

noncomputable def terminal (A : Raw K j) : Bool :=
  decide (A.1 = 1) && (perms j).all fun s => decide (row A 0 s (List.replicate j 0) = 1)

noncomputable def transition (A B : Raw K j) (g : Flat.Block K) (l : Bool) : Bool :=
  decide (A.1 ≤ j.factorial * g.2.1 ^ j) && (tuples j g.1).all fun z => (List.range B.1).all fun a =>
    (perms j).all fun s => (tuples j g.2.1).all fun x =>
      decide (lhs A z a s x = rhs B g l z a s x)

noncomputable def sweep (u : Data K) (s : List ℕ) (t : List (Raw K j)) : Bool :=
  decide (t.length = u.length + 1) && initial (t.getD 0 default) &&
  terminal (t.getD u.length default) &&
  (List.range u.length).all fun i =>
    transition (t.getD i default) (t.getD (i+1) default) (u.getD i default) (decide (i ∈ s))

abbrev Cert (K : Type) (j : ℕ) := Data K × List ℕ × List (List (Raw K j))

noncomputable def check (c : Encoding.Code K) (j : ℕ) (s : Encoding.Bits)
    (z : Cert K j) : Bool :=
  let u := z.1
  let p := z.2.1
  Flat.legal u && decide (Flat.write c u = s) && Fixed.valid u.length p &&
    decide (z.2.2.length = u.length+1) &&
    (List.range (u.length+1)).all (fun i => sweep u (p.take i) (z.2.2.getD i []))

end TTOrder.Local
