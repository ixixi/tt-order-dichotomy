module

public import TTOrderMachine.FlatChannels.Sweep
import TTOrder.Cost.Height.Input
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain

/-! A single pivot label can be reused on every block outside the
left and right boundaries. The resulting lists are over the grid
field, and still span after any prescribed scalar extension. -/

@[expose] public section
namespace TTOrder.FlatChannels

open Encoding RawBasis Cslib.Encoding Turing.MultiTapeTM ComputableInPolyTime

variable {K L F : Type} [Field K] [Field L] [Field F] {c : Code K} {r : Reader c}
  {e : L ↪ Encoding.Bits} {φ : K →+* L} {ψ : L →+* F}

abbrev Request (L : Type) :=
  Encoding.Bits × List ℕ × List ℕ × List ℕ × FlatPivot.Raw L

abbrev encRequest (e : L ↪ Encoding.Bits) :=
  encProd encBits (encProd (encList encUnary) (encProd (encList encUnary)
    (encProd (encList encUnary) (FlatPivot.encRaw e))))

structure Provider (E : FlatPivot.Extractor r φ ψ e) where
  pull : ∀ j, Request L → List (Prepare.Mat L j)
  time : ∀ j, ComputableInPolyTime (pull j) (encRequest e) (encList (Characters.encMat j e))
  size : ∀ j a, (pull j a).length ≤ j*j
  correct : ∀ j, ∀ {s : Encoding.Bits} {u : Input K}, Input.decode r s = some u →
    ∀ l t b, ∀ hd : Disjoint (side u.d l) (side u.d t),
      Disjoint (side u.d l) (side u.d b) → Disjoint (side u.d t) (side u.d b) →
      ∀ D : Prepare.Data L u.n (side u.d l) (side u.d t) j,
        FlatPivot.Represents (E.find j (s,l,t)) D →
        ∀ hv : D.Valid (fun x => φ (u.eval x)) hd,
          Prepare.space (pull j (s,l,t,b,E.find j (s,l,t))) =
            (D.pivot (fun x => φ (u.eval x)) hd hv).V (side u.d b)

theorem Provider.extended {E : FlatPivot.Extractor r φ ψ e} (A : Provider E)
    (j : ℕ) {s : Encoding.Bits} {u : Input K} (hu : Input.decode r s = some u)
    (l t b : List ℕ) (hd : Disjoint (side u.d l) (side u.d t))
    (hl : Disjoint (side u.d l) (side u.d b)) (ht : Disjoint (side u.d t) (side u.d b))
    (D : Prepare.Data L u.n (side u.d l) (side u.d t) j)
    (hz : FlatPivot.Represents (E.find j (s,l,t)) D) (hv : D.Valid (fun x => φ (u.eval x)) hd) :
    Prepare.space ((A.pull j (s,l,t,b,E.find j (s,l,t))).map ψ.mapMatrix) =
      ((D.map ψ).pivot (fun x => ψ (φ (u.eval x))) hd (hv.map ψ)).V (side u.d b) :=
  space_map ψ hv hl ht (A.correct j hu l t b hd hl ht D hz hv)

theorem request_time (j : ℕ) (op : Characters.Arithmetic e) (hrank : RankTime e)
    {q : ℕ → ℕ} (hq : ComputableInPolyTime q encUnary encUnary)
    {a : Encoding.Bits → Flat.Data L} (ha : ComputableInPolyTime a encBits (Flat.encData e)) :
    ComputableInPolyTime (fun p : Request L =>
      coefficients j (clip e 1 (q p.1.length) (j*j*p.1.length)) (a p.1)
        p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2) (encRequest e) (encList (Characters.encMat j e)) := by
  have h : ComputableInPolyTime (fun p => p) (encRequest e) (encRequest e) := id'
  have hs := fst' h
  exact coefficients_time j op hrank hq (length_bits.comp hs) (ha.comp hs)
    (fst' (snd' h)) (fst' (snd' (snd' h))) (fst' (snd' (snd' (snd' h))))
    (snd' (snd' (snd' (snd' h))))

def allowance (j N : ℕ) := 2*Height.rowBits (j+1) N N + 2*(N*(j+1)) + 11

theorem rat_safe (j : ℕ) {s : Encoding.Bits} {u : Input ℚ}
    (hu : Input.decode ratReader s = some u) (l t : List ℕ) :
    Safe j (clip encRat 1 (allowance j s.length) (j*j*s.length))
      u.train l t (FlatPivot.rational j s.length (Flat.data u.train) l t) := by
  obtain ⟨hn,hm,_,hb,_⟩ := Input.read_bounds ratReader hu
  have hw (i : ℕ) (hi : i ≤ (List.finRange u.d).length) := (hb i (by simpa using hi)).2
  have he := Height.input_bounds hu
  have hd := List.length_finRange.trans_le hn
  have hz : Bounded j (FlatPivot.rational j s.length (Flat.data u.train) l t) :=
    bound_witness u.train l t u.positive (Partial.rational_size _ _ _ he hd)
      hw hn hm (FlatPivot.keep_guard _ (fun x h => (Flat.encRat_le_word x).trans h))
  exact safe (fun i => ⟨0,u.positive i⟩) hw (fun _ => rational_size _ hz he hd)
    (fun _ ha hv h => clip_eq ha hv (fun v hh a ha => (Flat.encRat_le_word a).trans (h v hh a ha)))

noncomputable def overRat (ψ : ℚ →+* F) : Provider (FlatPivot.overRat ψ) where
  pull := fun j p => coefficients j (clip encRat 1 (allowance j p.1.length) (j*j*p.1.length))
    (Parsing.candidate Parsing.rational p.1) p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2
  time := fun j => request_time j Characters.rational_arithmetic rational_rank_time
    (q := allowance j) (Partial.allowance_time (j+1)) (Parsing.candidate_time Parsing.rational_fast)
  size := fun _ _ => size _ _ _ _ _ _ _
  correct := by
    intro j s u hu l t b hd hl ht D hz hv
    dsimp only [FlatPivot.overRat] at hz ⊢
    rw [show Parsing.candidate Parsing.rational s = _ from (decoded (testQ 1) hu).2] at hz ⊢
    exact space_eq (fun i => ⟨0,u.positive i⟩) hz hv (rat_safe j hu l t) hl ht

theorem finite_safe [Finite L] (j : ℕ) (φ : K →+* L) {s : Encoding.Bits} {u : Input K}
    (hu : Input.decode r s = some u) (l t : List ℕ) (z : FlatPivot.Raw L) :
    Safe j (clip (encFinite L) 1 (Nat.card L) (j*j*s.length))
      (Six.lift φ u.train) l t z := by
  obtain ⟨_,_,_,hb,_⟩ := Input.read_bounds r hu
  have hw (i : ℕ) (hi : i ≤ (List.finRange u.d).length) :
      (Six.lift φ u.train).bond i ≤ s.length := by
    rw [Six.bonds]
    exact (hb i (by simpa using hi)).2
  exact safe (fun i => ⟨0,u.positive i⟩) hw (fun _ => trivial_size _ _)
    (fun _ ha hv _ => finite_clip ha hv)

noncomputable def overFinite [Fintype K] [DecidableEq K] [Fintype L] [DecidableEq L]
    (r : Reader c) (φ : K →+* L) (S : Finset L) (hs : 5 < S.card) (ψ : L →+* F) :
    Provider (FlatPivot.overFinite r φ S hs ψ) where
  pull := fun j p => coefficients j (clip (encFinite L) 1 (Nat.card L) (j*j*p.1.length))
    ((Parsing.candidate (Parsing.finite r) p.1).map (Six.mapBlock φ))
    p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2
  time := fun j => request_time j (Characters.finite_arithmetic L) (finite_rank_time L)
    (q := fun _ => Nat.card L) (const _)
    (a := fun s => (Parsing.candidate (Parsing.finite r) s).map (Six.mapBlock φ))
    ((Six.map_time φ).comp (Parsing.candidate_time (Parsing.finite_fast r)))
  size := fun _ _ => size _ _ _ _ _ _ _
  correct := by
    intro j s u hu l t b hd hl ht D hz hv
    dsimp only [FlatPivot.overFinite] at hz ⊢
    rw [show Parsing.candidate (Parsing.finite r) s = _ from (decoded (testF r 1) hu).2,
      ← Six.lift_data] at hz ⊢
    have he (h' : D.Valid (Six.lift φ u.train).eval hd) := space_eq (fun i => ⟨0,u.positive i⟩) hz h' (finite_safe j φ hu l t _) hl ht
    rw [Six.eval] at he
    exact he hv

end TTOrder.FlatChannels
