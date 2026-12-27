module

public import TTOrderMachine.FlatPivot.Spec
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain

/-! Obtain a pivot over the grid field from a bit string and two
disjoint sets of axes. The rank hypothesis may refer to any further
field extension. -/

@[expose] public section
namespace TTOrder.FlatPivot

open Encoding RawBasis Cslib.Encoding Turing.MultiTapeTM ComputableInPolyTime

variable {K L F : Type} [Field K] [Field L] [Field F] {c : Code K} {r : Reader c}
  {e : L ↪ Encoding.Bits} {φ : K →+* L} {ψ : L →+* F}

structure Extractor (r : Reader c) (φ : K →+* L) (ψ : L →+* F) (e : L ↪ Encoding.Bits) where
  find : ℕ → Partial.Request → Raw L
  time : ∀ j, ComputableInPolyTime (find j) Partial.encRequest (encRaw e)
  correct : ∀ j, j ≤ 5 → ∀ {s : Encoding.Bits} {u : Input K}, Input.decode r s = some u →
    ∀ l t, ∀ hd : Disjoint (side u.d l) (side u.d t),
      j ≤ partialRank (fun x => ψ (φ (u.eval x))) (side u.d l) (side u.d t) →
        ∃ D : Prepare.Data L u.n (side u.d l) (side u.d t) j,
          Represents (find j (s,l,t)) D ∧ D.Valid (fun x => φ (u.eval x)) hd

theorem Extractor.extended (E : Extractor r φ ψ e) (j : ℕ) (hj : j ≤ 5)
    {s : Encoding.Bits} {u : Input K} (hu : Input.decode r s = some u)
    (l t : List ℕ) (hd : Disjoint (side u.d l) (side u.d t))
    (hr : j ≤ partialRank (fun x => ψ (φ (u.eval x))) (side u.d l) (side u.d t)) :
    ∃ D : Prepare.Data L u.n (side u.d l) (side u.d t) j,
      Represents (E.find j (s,l,t)) D ∧ D.Valid (fun x => φ (u.eval x)) hd ∧
      (D.map ψ).Valid (fun x => ψ (φ (u.eval x))) hd := by
  obtain ⟨D,hD,hv⟩ := E.correct j hj hu l t hd hr
  exact ⟨D,hD,hv,hv.map ψ⟩

noncomputable def overRat (ψ : ℚ →+* F) : Extractor ratReader (RingHom.id ℚ) ψ encRat where
  find := fun j p => rational j p.1.length (Parsing.candidate Parsing.rational p.1) p.2.1 p.2.2
  time := by
    intro j
    have h : ComputableInPolyTime (fun x => x) Partial.encRequest Partial.encRequest := id'
    have hs := fst' h
    have ht := (rational_time j).comp ((length_bits.comp hs).prod
      (((Parsing.candidate_time Parsing.rational_fast).comp hs).prod (snd' h)))
    simpa only [Function.comp_def] using ht
  correct := by
    intro j _ s u hu l t hd hr
    have hc : j < (Height.grid j).card := by rw [Height.grid_card]; omega
    rw [show Parsing.candidate Parsing.rational s = _ from (decoded (testQ 1) hu).2]
    exact rational_spec j hu l t hd ((generic_threshold ψ u.eval hd hc).mp hr)

noncomputable def overFinite [Fintype K] [DecidableEq K] [Fintype L] [DecidableEq L]
    (r : Reader c) (φ : K →+* L) (S : Finset L) (hs : 5 < S.card) (ψ : L →+* F) :
    Extractor r φ ψ (encFinite L) where
  find := fun j p => finite S j p.1.length
    ((Parsing.candidate (Parsing.finite r) p.1).map (Six.mapBlock φ)) p.2.1 p.2.2
  time := by
    intro j
    have h : ComputableInPolyTime (fun x => x) Partial.encRequest Partial.encRequest := id'
    have h₁ := (Parsing.candidate_time (Parsing.finite_fast r)).comp (fst' h)
    have ht := (finite_time L S j).comp ((length_bits.comp (fst' h)).prod
      (((Six.map_time φ).comp h₁).prod (snd' h)))
    simpa only [Function.comp_def] using ht
  correct := by
    intro j hj s u hu l t hd hr
    have hc := hj.trans_lt hs
    obtain ⟨hn,hm,_,hb,_⟩ := Input.read_bounds r hu
    have hw (i : ℕ) (hi : i ≤ (List.finRange u.d).length) :
        (Six.lift φ u.train).bond i ≤ s.length := by
      rw [Six.bonds]
      exact (hb i (by simpa using hi)).2
    have hk : j ≤ partialRank (Six.lift φ u.train).eval (side u.d l) (side u.d t) := by
      rw [Six.eval]
      exact (generic_threshold ψ _ hd hc).mp hr
    rw [show Parsing.candidate (Parsing.finite r) s = _ from (decoded (testF r 1) hu).2,
      ← Six.lift_data]
    have h := finite_spec S j (Six.lift φ u.train) l t hd u.positive hc hw hn hm hk
    rw [Six.eval] at h
    exact h

end TTOrder.FlatPivot
