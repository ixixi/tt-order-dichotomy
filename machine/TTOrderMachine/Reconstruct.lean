module

public import TTOrderMachine.Permutation
public import TTOrderMachine.FlatPoint
public import TTOrderMachine.FlatSolve
public import TTOrderMachine.BuildTime
public import TTOrderMachine.FindTime
public import TTOrder.Cost.FlatBuild
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain

/-! A polynomial-time map from the original bit string and an order
to the bit string of a minimal train. A rejected pair returns no word. -/

@[expose] public section
namespace TTOrder.FlatBuild

open Encoding Cslib.Encoding Turing.MultiTapeTM ComputableInPolyTime RawBasis

variable {K : Type} [Field K] [DecidableEq K] {c : Code K} {r : Reader c}
  {e : K ↪ Encoding.Bits} {b : ℕ}

abbrev Probe (K : Type) := ℕ × Flat.Data K × Path
abbrev encProbe {K : Type} (e : K ↪ Encoding.Bits) :=
  encProd encUnary (encProd (Flat.encData e) (encList encUnary))

structure Builder (r : Reader c) (b : ℕ) (e : K ↪ Encoding.Bits) extends RawBasis.Test r b e where
  point : ℕ → Flat.Data K → Value K
  find : ℕ → Flat.Data K → Finder
  sample_time : ComputableInPolyTime (fun t : Probe K => point t.1 t.2.1 t.2.2) (encProbe e) e
  search_time : ComputableInPolyTime (fun t : Probe K => find t.1 t.2.1 t.2.2) (encProbe e)
    (encProd encUnary Labelled.encLabel)
  solve_time : ComputableInPolyTime (fun p : FlatSolve.Args K =>
    FlatSolve.solve b p.1 p.2.1 p.2.2.1 p.2.2.2) (FlatSolve.encArgs e) e
  accurate : ∀ {s X}, Input.decode r s = some X →
    Accurate X.eval (point s.length (Flat.data X.train))
  finds : ∀ {s X}, Input.decode r s = some X →
    Finds X.eval b (find s.length (Flat.data X.train))

noncomputable def builderQ (b : ℕ) : Builder ratReader b encRat where
  toTest := testQ b
  point := FlatPoint.rational
  find := rationalFind b
  sample_time := FlatPoint.rational_time
  search_time := rationalFind_time b
  solve_time := FlatSolve.rational_time b
  accurate := fun h => FlatPoint.rational_eq h
  finds := fun h => rationalFind_spec b h

noncomputable def builderF [Fintype K] (r : Reader c) (b : ℕ) : Builder r b (encFinite K) where
  toTest := testF r b
  point := FlatPoint.finite K
  find := finiteFind K b
  sample_time := FlatPoint.finite_time _
  search_time := finiteFind_time _ b
  solve_time := FlatSolve.finite_time _ b
  accurate := fun h => FlatPoint.finite_eq r h
  finds := fun h => finiteFind_spec r b h

abbrev Pair := Encoding.Bits × Path
abbrev encPair := encProd encBits (encList encUnary)

noncomputable def emit (B : Builder r b e) (p : Pair) : Encoding.Bits :=
  let u := Parsing.candidate B.letter p.1
  Flat.write c (run (B.point p.1.length u) (B.find p.1.length u) b (u.map Prod.fst) p.2)

noncomputable def build (B : Builder r b e) (p : Pair) : Option Encoding.Bits :=
  if Parsing.valid B.letter p.1 &&
    order b (B.guard p.1.length) (Parsing.candidate B.letter p.1) p.2 then some (emit B p)
  else none

theorem emit_time (B : Builder r b e) : ComputableInPolyTime (emit B) encPair encBits := by
  have hs := fst encBits (encList encUnary)
  have hv := snd encBits (encList encUnary)
  have hu := (Parsing.candidate_time B.fast).comp hs
  have hd := mapWithInput (f := fun _ g => g.1) hu (fst' (snd' id'))
  have hp := fst encPair (encList encUnary)
  have ha := ((length_bits.comp hs).comp hp).prod
    ((hu.comp hp).prod (snd encPair (encList encUnary)))
  exact (Flat.write_time e c B.fast.put).comp
    (run_time (eval := fun p : Pair => B.point p.1.length (Parsing.candidate B.letter p.1))
      (find := fun p : Pair => B.find p.1.length (Parsing.candidate B.letter p.1))
      b B.solve_time (B.sample_time.comp ha) (B.search_time.comp ha) hd hv)

theorem build_time (B : Builder r b e) :
    ComputableInPolyTime (build B) encPair (encSilentOption encBits) := by
  have hs := fst encBits (encList encUnary)
  have hp := snd encBits (encList encUnary)
  exact ite' (bool_and' ((Parsing.valid_time B.fast).comp hs) (B.toTest.time hs hp))
    ((optionSome _).comp (emit_time B)) (const none)

theorem emit_spec (B : Builder r b e) (hb : 1 ≤ b) {s : Encoding.Bits} {X : Input K}
    (h : Input.decode r s = some X) {v : List (Fin X.d)} (hv : Fits X.eval b v) :
    Represents r X b v (emit B (s,v.map Fin.val)) := by
  simp only [emit,(decoded B.toTest h).2,Flat.dims]
  exact writes r (B.accurate h) (B.finds h) hb hv

theorem build_none (B : Builder r b e) (hb : 1 ≤ b) (p : Pair) :
    build B p = none ↔ p ∉ given r b := by
  have h : (Parsing.valid B.letter p.1 && order b (B.guard p.1.length)
      (Parsing.candidate B.letter p.1) p.2) = true ↔ p ∈ given r b := by
    rw [Bool.and_eq_true]
    constructor
    · rintro ⟨hv,hw⟩
      obtain ⟨u,hx⟩ := (Parsing.valid_iff _ r _).mp hv
      rw [(decoded B.toTest hx).2] at hw
      exact ⟨u,hx,(B.toTest.matches hb hx _).mp hw⟩
    · rintro ⟨u,hx,hw⟩
      obtain ⟨hv,he⟩ := decoded B.toTest hx
      rw [he]
      exact ⟨hv,(B.toTest.matches hb hx _).mpr hw⟩
  rw [build,← h]
  split <;> simp_all

theorem build_spec (B : Builder r b e) (hb : 1 ≤ b) {s : Encoding.Bits} {X : Input K}
    (h : Input.decode r s = some X) {v : List (Fin X.d)} (hv : Fits X.eval b v) :
    ∃ y, build B (s,v.map Fin.val) = some y ∧ Represents r X b v y := by
  refine ⟨_,?_,emit_spec B hb h hv⟩
  have hn : build B (s,v.map Fin.val) ≠ none := fun he =>
    (build_none B hb _).mp he ⟨X,h,v,rfl,hv⟩
  unfold build at hn ⊢
  split <;> simp_all

def Reconstruction (r : Reader c) (b : ℕ) : Prop :=
  ∃ g : Pair → Option Encoding.Bits,
    ComputableInPolyTime g encPair (encSilentOption encBits) ∧
    (∀ p, g p = none ↔ p ∉ given r b) ∧
    ∀ (s : Encoding.Bits) (X : Input K), Input.decode r s = some X →
      ∀ v : List (Fin X.d), Fits X.eval b v →
        ∃ y, g (s,v.map Fin.val) = some y ∧ Represents r X b v y

theorem reconstruction (B : Builder r b e) (hb : 1 ≤ b) : Reconstruction r b :=
  ⟨build B,build_time _,build_none _ hb,fun _ _ h _ hv => build_spec B hb h hv⟩

theorem rational_reconstruction (hb : 1 ≤ b) : Reconstruction ratReader b :=
  reconstruction (builderQ b) hb

theorem finite_reconstruction [Fintype K] (r : Reader c) (hb : 1 ≤ b) : Reconstruction r b :=
  reconstruction (builderF r b) hb

end TTOrder.FlatBuild
