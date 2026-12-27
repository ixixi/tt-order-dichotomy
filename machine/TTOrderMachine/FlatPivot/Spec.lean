module

public import TTOrderMachine.FlatPivot.Travel
import TTOrder.Cost.Height.Input

/-! Output from the explicit train. For rational entries the allowed
word size depends on the input length. Over a fixed finite field it
is constant. -/

@[expose] public section
namespace TTOrder.FlatPivot

open Cslib.Encoding Turing.MultiTapeTM ComputableInPolyTime RawBasis Encoding

variable {K : Type} [Field K] {d N : ℕ} {n : Fin d → ℕ}

noncomputable def rational (j N : ℕ) (u : Flat.Data ℚ) (l r : List ℕ) : Raw ℚ :=
  witness (Height.grid j) j
    (keep (Height.grid j) encRat j (2*Height.rowBits j N N + 2*(N*j) + 11) N) u l r

theorem rational_time (j : ℕ) :
    ComputableInPolyTime (fun p : ℕ × Flat.Data ℚ × List ℕ × List ℕ =>
      rational j p.1 p.2.1 p.2.2.1 p.2.2.2) (Partial.encInput encRat) (encRaw encRat) :=
  witness_time (Height.grid j) j Local.rational_operations rational_rank_time
    (q := fun n => 2*Height.rowBits j n n + 2*(n*j) + 11) (Partial.allowance_time j)

theorem rational_spec (j : ℕ) {s : Encoding.Bits} {X : Input ℚ}
    (hx : Input.decode ratReader s = some X) (l r : List ℕ)
    (hd : Disjoint (side X.d l) (side X.d r))
    (hk : j ≤ partialRank X.eval (side X.d l) (side X.d r)) :
    ∃ D : Prepare.Data ℚ X.n (side X.d l) (side X.d r) j,
      Represents (rational j s.length (Flat.data X.train) l r) D ∧ D.Valid X.eval hd := by
  obtain ⟨hn,hm,_,hb,_⟩ := Input.read_bounds ratReader hx
  have hw (i : ℕ) (hi : i ≤ (List.finRange X.d).length) := (hb i (by simpa using hi)).2
  have hc : j < (Height.grid j).card := by rw [Height.grid_card]; omega
  exact witness_spec X.train l r hd X.positive hc
    (Partial.rational_size _ _ _ (Height.input_bounds hx) (List.length_finRange.trans_le hn))
    hw hn hm (keep_guard _ (fun x h => (Flat.encRat_le_word x).trans h)) hk

variable [DecidableEq K]

noncomputable def finite [Finite K] (S : Finset K) (j N : ℕ) (u : Flat.Data K)
    (l r : List ℕ) : Raw K :=
  witness S j (keep S (encFinite K) j (Nat.card K) N) u l r

theorem finite_time (K : Type) [Field K] [Fintype K] [DecidableEq K] (S : Finset K) (j : ℕ) :
    ComputableInPolyTime (fun p : ℕ × Flat.Data K × List ℕ × List ℕ =>
      finite S j p.1 p.2.1 p.2.2.1 p.2.2.2)
      (Partial.encInput (encFinite K)) (encRaw (encFinite K)) :=
  witness_time S j (Local.finite_operations K) (finite_rank_time K)
    (q := fun _ => Nat.card K) (const _)

theorem finite_spec [Finite K] (S : Finset K) (j : ℕ) (C : Train K n (List.finRange d) 1)
    (l r : List ℕ) (hd : Disjoint (side d l) (side d r)) (hm : ∀ i, 0 < n i)
    (hc : j < S.card) (hw : ∀ t ≤ (List.finRange d).length, C.bond t ≤ N)
    (hl : d ≤ N) (hn : ∀ i, n i ≤ N)
    (hk : j ≤ partialRank C.eval (side d l) (side d r)) :
    ∃ D : Prepare.Data K n (side d l) (side d r) j,
      Represents (finite S j N (Flat.data C) l r) D ∧ D.Valid C.eval hd :=
  witness_spec C l r hd hm hc (Partial.trivial_size _ _ _ _ _) hw hl hn
    (keep_guard _ (fun x _ => (length_encFinite_lt x).le)) hk

end TTOrder.FlatPivot
