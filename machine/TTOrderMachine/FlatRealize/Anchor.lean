module

public import TTOrderMachine.FlatRealize
public import TTOrderMachine.FlatChannels
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain

/-! The empty-block channel sweep returns the same pivot minor as
the label extractor. Its entries and the endpoint maps are over the
grid field even when the selection argument uses a larger field. -/

@[expose] public section
namespace TTOrder.FlatRealize

open Encoding RawBasis Cslib.Encoding Turing.MultiTapeTM ComputableInPolyTime

variable {K L F : Type} [Field K] [Field L] [Field F] {c : Code K} {r : Reader c}
  {e : L ↪ Encoding.Bits} {φ : K →+* L} {ψ : L →+* F}

structure Anchor (E : FlatPivot.Extractor r φ ψ e) where
  get : ∀ j, Partial.Request → Prepare.Mat L j
  time : ∀ j, ComputableInPolyTime (get j) Partial.encRequest (Characters.encMat j e)
  correct : ∀ j, ∀ {s : Encoding.Bits} {u : Input K}, Input.decode r s = some u →
    ∀ l t, ∀ hd : Disjoint (side u.d l) (side u.d t),
      ∀ D : Prepare.Data L u.n (side u.d l) (side u.d t) j,
        FlatPivot.Represents (E.find j (s,l,t)) D →
        ∀ hv : D.Valid (fun x => φ (u.eval x)) hd,
          get j (s,l,t) = (D.pivot (fun x => φ (u.eval x)) hd hv).minor

theorem Anchor.extended {E : FlatPivot.Extractor r φ ψ e} (a : Anchor E)
    (j : ℕ) {s : Encoding.Bits} {u : Input K} (hu : Input.decode r s = some u)
    (l t : List ℕ) (hd : Disjoint (side u.d l) (side u.d t))
    (D : Prepare.Data L u.n (side u.d l) (side u.d t) j)
    (hz : FlatPivot.Represents (E.find j (s,l,t)) D) (hv : D.Valid (fun x => φ (u.eval x)) hd) :
    ψ.mapMatrix (a.get j (s,l,t)) =
      ((D.map ψ).pivot (fun x => ψ (φ (u.eval x))) hd (hv.map ψ)).minor := by
  rw [FlatChannels.minor_map ψ hv,a.correct j hu l t hd D hz hv]

theorem minor_time (j : ℕ) (op : Local.Operations e) (hr : RankTime e)
    {q : ℕ → ℕ} (hq : ComputableInPolyTime q encUnary encUnary)
    {a : Encoding.Bits → Flat.Data L} (ha : ComputableInPolyTime a encBits (Flat.encData e))
    {z : Partial.Request → FlatPivot.Raw L}
    (hz : ComputableInPolyTime z Partial.encRequest (FlatPivot.encRaw e)) :
    ComputableInPolyTime (fun p : Partial.Request =>
      FlatChannels.minor j (clip e 1 (q p.1.length) (j*j*p.1.length)) (a p.1)
        p.2.1 p.2.2 (z p)) Partial.encRequest (Characters.encMat j e) := by
  have h : ComputableInPolyTime (fun p => p) Partial.encRequest Partial.encRequest := id'
  have hs := fst' h
  have h0 := FlatChannels.rows_time j op hr hq (length_bits.comp hs) (ha.comp hs)
    (fst' (snd' h)) (snd' (snd' h)) (const []) hz
  exact FlatChannels.unpack_time j (listGetDWithInput h0 (const 0) [])

noncomputable def overRat (ψ : ℚ →+* F) : Anchor (FlatPivot.overRat ψ) where
  get := fun j p => FlatChannels.minor j
    (clip encRat 1 (FlatChannels.allowance j p.1.length) (j*j*p.1.length))
    (Parsing.candidate Parsing.rational p.1) p.2.1 p.2.2 ((FlatPivot.overRat ψ).find j p)
  time := fun j => minor_time j Local.rational_operations rational_rank_time
    (q := FlatChannels.allowance j) (Partial.allowance_time (j+1))
    (Parsing.candidate_time Parsing.rational_fast) ((FlatPivot.overRat ψ).time j)
  correct := by
    intro j s u hu l t hd D hz hv
    dsimp only [FlatPivot.overRat] at hz ⊢
    rw [show Parsing.candidate Parsing.rational s = _ from (decoded (testQ 1) hu).2] at hz ⊢
    exact FlatChannels.minor_eq (fun i => ⟨0,u.positive i⟩) hz hv (FlatChannels.rat_safe j hu l t)

noncomputable def overFinite [Fintype K] [DecidableEq K] [Fintype L] [DecidableEq L]
    (r : Reader c) (φ : K →+* L) (S : Finset L) (hs : 5 < S.card) (ψ : L →+* F) :
    Anchor (FlatPivot.overFinite r φ S hs ψ) where
  get := fun j p => FlatChannels.minor j
    (clip (encFinite L) 1 (Nat.card L) (j*j*p.1.length))
    ((Parsing.candidate (Parsing.finite r) p.1).map (Six.mapBlock φ))
    p.2.1 p.2.2 ((FlatPivot.overFinite r φ S hs ψ).find j p)
  time := fun j => minor_time j (Local.finite_operations L) (finite_rank_time L)
    (q := fun _ => Nat.card L) (const _)
    (a := fun s => (Parsing.candidate (Parsing.finite r) s).map (Six.mapBlock φ))
    ((Six.map_time φ).comp (Parsing.candidate_time (Parsing.finite_fast r)))
    ((FlatPivot.overFinite r φ S hs ψ).time j)
  correct := by
    intro j s u hu l t hd D hz hv
    dsimp only [FlatPivot.overFinite] at hz ⊢
    rw [show Parsing.candidate (Parsing.finite r) s = _ from (decoded (testF r 1) hu).2,
      ← Six.lift_data] at hz ⊢
    have he (h' : D.Valid (Six.lift φ u.train).eval hd) :=
      FlatChannels.minor_eq (fun i => ⟨0,u.positive i⟩) hz h' (FlatChannels.finite_safe j φ hu l t _)
    rw [Six.eval] at he
    exact he hv

end TTOrder.FlatRealize
