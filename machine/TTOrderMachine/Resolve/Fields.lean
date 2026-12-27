module

public import TTOrderMachine.Resolve.Code

/-! Instantiate the large-family computation over the rationals and
over any fixed finite grid field. The ambient field is used only to
interpret the result of the computation. -/

@[expose] public section
namespace TTOrder.Resolve.Kit

open Encoding RawBasis Cslib.Encoding Turing.MultiTapeTM

noncomputable def ofRat : Kit ratReader (RingHom.id ℚ) (RingHom.id ℚ) encRat where
  parse := Parsing.candidate Parsing.rational
  fast := Parsing.candidate_time Parsing.rational_fast
  data := by
    intro s u hu
    rw [show Parsing.candidate Parsing.rational s = _ from (decoded (testQ 1) hu).2,
      Six.lift_data]
    have he : Six.mapBlock (RingHom.id ℚ) = id := by
      funext a
      simp [Six.mapBlock]
    rw [he,List.map_id]
  arith := Characters.rational_arithmetic
  alg := FlatAlgebra.rational_time
  roots := Characters.rationalRoots
  exactRoots := Characters.rational_exact
  rootsTime := Characters.rationalRoots_time
  closed := FlatChars.closed_id ℚ
  ext := FlatPivot.overRat (RingHom.id ℚ)
  provider := FlatChannels.overRat (RingHom.id ℚ)
  anchor := FlatRealize.overRat (RingHom.id ℚ)
  ranker := FlatAux.rational
  timed := FlatAux.rational_time

variable {K L F : Type} [Field K] [Field L] [Field F] {c : Code K}

noncomputable def gridCode (L : Type) [Fintype L] [DecidableEq L] : Code L :=
  fixed Finset.univ.toList (fun _ => by simp)

noncomputable def ofFinite [Fintype K] [DecidableEq K] [Fintype L] [DecidableEq L]
    (r : Reader c) (φ : K →+* L) (S : Finset L) (hs : 5 < S.card)
    (ψ : L →+* F) (hψ : FlatChars.Closed ψ) : Kit r φ ψ (encFinite L) where
  parse := fun s => (Parsing.candidate (Parsing.finite r) s).map (Six.mapBlock φ)
  fast := (Six.map_time φ).comp (Parsing.candidate_time (Parsing.finite_fast r))
  data := by
    intro s u hu
    rw [show Parsing.candidate (Parsing.finite r) s = _ from (decoded (testF r 1) hu).2,
      Six.lift_data]
  arith := Characters.finite_arithmetic L
  alg := FlatAlgebra.finite_time L
  roots := Characters.finiteRoots L
  exactRoots := Characters.finite_exact L
  rootsTime := Characters.finiteRoots_time L
  closed := hψ
  ext := FlatPivot.overFinite r φ S hs ψ
  provider := FlatChannels.overFinite r φ S hs ψ
  anchor := FlatRealize.overFinite r φ S hs ψ
  ranker := FlatAux.finite (gridCode L)
  timed := FlatAux.finite_time (gridCode L)

end TTOrder.Resolve.Kit
