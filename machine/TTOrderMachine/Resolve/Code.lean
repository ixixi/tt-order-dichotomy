module

public import TTOrder.Cost.Queue.Budget
public import TTOrder.Cost.FlatChars.Perm
public import TTOrderMachine.Connected
public import TTOrderMachine.FlatAux
public import TTOrderMachine.FlatChars
public import TTOrderMachine.FlatSelect.Provider
public import TTOrderMachine.FlatRealize.Anchor
public import TTOrderMachine.RatingTime

/-! A large family is processed using one pivot and tables over the
field of the grid. No operations on general rational functions are
part of the machine. -/

@[expose] public section
namespace TTOrder.Resolve
open Queue Encoding Cslib.Encoding Turing.MultiTapeTM

variable {K L F : Type} [Field K] [Field L] [DecidableEq L] [Field F] {c : Code K}
  {r : Reader c} {φ : K →+* L} {ψ : L →+* F} {e : L ↪ Encoding.Bits}

structure Kit (r : Reader c) (φ : K →+* L) (ψ : L →+* F) (e : L ↪ Encoding.Bits) where
  parse : Encoding.Bits → Flat.Data L
  fast : ComputableInPolyTime parse encBits (Flat.encData e)
  data : ∀ {s : Encoding.Bits} {u : Input K}, Input.decode r s = some u →
    parse s = Flat.data (Six.lift φ u.train)
  arith : Characters.Arithmetic e
  alg : ∀ j, FlatAlgebra.Fast j e
  roots : L × L → List L
  exactRoots : Characters.Exact roots
  rootsTime : ComputableInPolyTime roots (encProd e e) (encList e)
  closed : FlatChars.Closed ψ
  ext : FlatPivot.Extractor r φ ψ e
  provider : FlatChannels.Provider ext
  anchor : FlatRealize.Anchor ext
  ranker : FlatAux.Ranker L
  timed : FlatAux.Ranker.Timed e ranker

namespace Kit
variable (k : Kit r φ ψ e)

noncomputable def select (j : ℕ) (s : Encoding.Bits) (l t : Word) (U : Batch) :=
  FlatSelect.run (fun b => k.provider.pull j (s,l,t,b,k.ext.find j (s,l,t))) U

def solve (j : ℕ) (s : Encoding.Bits) (l t : Word) (O : FlatAux.Output L) (b : Word) :=
  FlatAux.solve k.ranker j (k.parse s) l t b (k.ext.find j (s,l,t)) O

noncomputable def rows (j : ℕ) (s : Encoding.Bits) (l t : Word) (m : Store)
    (xs : List (Prepare.Mat L j)) (d : ℕ) :=
  let M := k.anchor.get j (s,l,t)
  if decide (d = 2) then
    two m ((Characters.records k.roots xs).map (FlatChars.coeffs xs))
      (fun cs => k.solve j s l t (FlatRealize.plus2 j M xs cs))
  else three (k.solve j s l t (FlatRealize.regular3 j M xs))

noncomputable def process (j : ℕ) (s : Encoding.Bits) (l t : Word)
    (m : Store) (S : Word) (U : Batch) : Instruction :=
  let z := k.select j s l t U
  if decide (4 ≤ z.2.2) then halt
  else Queue.restore S z.1 (k.rows j s l t m z.2.1 z.2.2)

noncomputable def heavy (s : Encoding.Bits) : Heavy := fun m S U j =>
  let l := minus S U.flatten
  let t := FlatBook.neg (List.range (k.parse s).length) S
  if decide (j = 1) then k.process 1 s l t m S U
  else if decide (j = 2) then k.process 2 s l t m S U
  else if decide (j = 3) then k.process 3 s l t m S U
  else if decide (j = 4) then k.process 4 s l t m S U
  else k.process 0 s l t m S U

end Kit
end TTOrder.Resolve
