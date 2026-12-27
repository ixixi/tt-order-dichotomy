module

public import TTOrderMachine.PartialTime
public import TTOrderMachine.TestOrder
public import TTOrder.Cost.Partial.Check
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat

/-! Generic partial ranks computed from the original bits. The same
machine works for all further field extensions of the chosen grid. -/

@[expose] public section
namespace TTOrder.Partial

open Encoding RawBasis Cslib.Encoding Turing.MultiTapeTM ComputableInPolyTime

abbrev Request := Encoding.Bits × List ℕ × List ℕ
abbrev encRequest := encProd encBits (encProd (encList encUnary) (encList encUnary))

variable {K L F : Type} [Field K] [Field L] [Field F] {c : Code K} {r : Reader c}

structure Probe (r : Reader c) (φ : K →+* L) where
  lower : ℕ → Request → Bool
  time : ∀ j, ComputableInPolyTime (lower j) encRequest encBool
  correct : ∀ j, j ≤ 5 → ∀ {s : Encoding.Bits} {u : Input K},
    Input.decode r s = some u → ∀ l t, Disjoint (side u.d l) (side u.d t) →
    (lower j (s,l,t) = true ↔ partialRank (fun x => φ (u.eval x)) (side u.d l) (side u.d t) < j)

set_option maxHeartbeats 800000 in
noncomputable def rational (ψ : ℚ →+* F) : Probe ratReader ψ where
  lower := fun j p => check (Height.grid j) j
    (clip encRat j (2*Height.rowBits j p.1.length p.1.length + 2*(p.1.length*j) + 11) p.1.length)
    (Parsing.candidate Parsing.rational p.1) p.2.1 p.2.2
  time := by
    intro j
    have h : ComputableInPolyTime (fun x => x) encRequest encRequest := id'
    have hs := fst' h
    have ht := (rational_time j).comp ((length_bits.comp hs).prod
      (((Parsing.candidate_time Parsing.rational_fast).comp hs).prod (snd' h)))
    exact ht
  correct := by
    intro j _ s u hu l t hd
    have hc : j < (Height.grid j).card := by rw [Height.grid_card]; omega
    obtain ⟨hn,_,_,hb,_⟩ := Input.read_bounds ratReader hu
    have hw (i : ℕ) (hi : i ≤ (List.finRange u.d).length) :=
      (hb i (by simpa using hi)).2
    rw [show Parsing.candidate Parsing.rational s = _ from (decoded (testQ 1) hu).2]
    rw [← not_le, generic_threshold ψ u.eval hd hc,not_le]
    exact check_iff _ _ _ hd u.positive
      (rational_size _ _ _ (Height.input_bounds hu) (List.length_finRange.trans_le hn))
      hw (fun _ ha hv hz => clip_eq ha hv (fun v hh a hh' =>
        (Flat.encRat_le_word a).trans (hz v hh a hh'))) hc

set_option maxHeartbeats 800000 in
noncomputable def finite [Fintype K] [DecidableEq K] [Fintype L] [DecidableEq L]
    (r : Reader c) (φ : K →+* L) (S : Finset L) (hs : 5 < S.card) (ψ : L →+* F) :
    Probe r (ψ.comp φ) where
  lower := fun j p => check S j (clip (encFinite L) j (Nat.card L) p.1.length)
    ((Parsing.candidate (Parsing.finite r) p.1).map (Six.mapBlock φ)) p.2.1 p.2.2
  time := by
    intro j
    have h : ComputableInPolyTime (fun x => x) encRequest encRequest := id'
    have h₁ := (Parsing.candidate_time (Parsing.finite_fast r)).comp (fst' h)
    have ht := (finite_time L S j).comp ((length_bits.comp (fst' h)).prod
      (((Six.map_time φ).comp h₁).prod (snd' h)))
    exact ht
  correct := by
    intro j hj s u hu l t hd
    have hc := hj.trans_lt hs
    have hw (i : ℕ) (hi : i ≤ (List.finRange u.d).length) :
        (Six.lift φ u.train).bond i ≤ s.length := by
      rw [Six.bonds]
      exact ((Input.read_bounds r hu).2.2.2.1 i (by simpa using hi)).2
    rw [show Parsing.candidate (Parsing.finite r) s = _ from (decoded (testF r 1) hu).2,
      ← Six.lift_data]
    rw [check_iff _ _ _ hd u.positive (trivial_size _ _ _ _ _) hw
      (fun _ ha hv _ => finite_clip ha hv) hc,Six.eval,← not_le,← not_le,← generic_threshold ψ _ hd hc]
    rfl


variable {φ : K →+* L}

def Probe.scan (p : Probe r φ) : ℕ → Request → ℕ
  | 0, _ => 0
  | j+1, x => if p.lower (j+1) x then p.scan j x else j+1

theorem Probe.scan_time (p : Probe r φ) (j : ℕ) :
    ComputableInPolyTime (p.scan j) encRequest encUnary := by
  induction j with
  | zero => exact const 0
  | succ j ih => exact ite' (p.time _) ih (const (j+1))

theorem Probe.scan_eq (p : Probe r φ) {s : Encoding.Bits} {u : Input K}
    (hu : Input.decode r s = some u) (l t : List ℕ) (hd : Disjoint (side u.d l) (side u.d t))
    {j : ℕ} (hj : j ≤ 5) :
    p.scan j (s,l,t) = min (partialRank (fun x => φ (u.eval x)) (side u.d l) (side u.d t)) j := by
  induction j with
  | zero => simp [scan]
  | succ j ih =>
    rw [scan]
    have hh := p.correct _ hj hu _ _ hd
    split
    · next h =>
        have ht := hh.mp h
        rw [ih (by omega),min_eq_left (Nat.le_of_lt_succ ht),min_eq_left ht.le]
    · next h => exact (min_eq_right (le_of_not_gt (mt hh.mpr h))).symm

theorem probes_finite [Fintype K] [DecidableEq K] (r : Reader c) :
    ∃ (F : Type) (_ : Field F) (_ : Infinite F) (φ : K →+* F), Nonempty (Probe r φ) := by
  obtain ⟨L,hL,hf,φ,he,l,_,hs,_⟩ := Six.finite_grid K
  let := Fintype.ofFinite L
  exact ⟨Extension L,inferInstance,Infinite.of_injective
    (algebraMap (Polynomial L) (Extension L)) (IsFractionRing.injective _ _),_,
    ⟨finite r φ _ hs (TTOrder.extend L)⟩⟩

end TTOrder.Partial
