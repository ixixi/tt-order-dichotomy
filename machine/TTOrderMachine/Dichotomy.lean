module

public import TTOrderMachine.Resolve.Proof

/-! Fixed-width ordering on unbounded, explicitly encoded trains.
The positive result includes the order and the minimal positive bonds.
The hardness result is for decision and already holds on a restricted
language with a fixed alphabet and deterministic transitions. -/

@[expose] public section
namespace TTOrder
open Encoding Cslib.Encoding Cslib.Complexity FlatBuild RawBasis Resolve

variable {K : Type} [Field K] {c : Code K}

theorem rational_four : Solvable ratReader 4 := by
  let p := Partial.rational (RingHom.id ℚ)
  have hc := Kit.ofRat.connected (testQ 4) p
  exact solves (builderQ 4) (by decide)
    (Grouping.searchable p (testQ 4) (by decide) (hc.rational (by decide)))

theorem finite_four [Finite K] (r : Reader c) : Solvable r 4 := by
  classical
  let := Fintype.ofFinite K
  obtain ⟨L,_,_,φ,_,l,_,hs,_⟩ := Six.finite_grid K
  let := Fintype.ofFinite L
  let : Infinite (RatFunc L) := Infinite.of_injective _ (RatFunc.algebraMap_injective L)
  let ψ : L →+* RatFunc L := RatFunc.C
  let k := Kit.ofFinite r φ _ hs ψ (FlatChars.closed_ratFunc L)
  let p := Partial.finite r φ _ hs ψ
  have hc := k.connected (testF r 4) p
  exact solves (builderF r 4) (by decide)
    (Grouping.searchable p (testF r 4) (by decide) (hc.finite (by decide)))

theorem fixed_small_in_p (b : ℕ) (hb : 1 ≤ b) (h : b ≤ 4) :
    Solvable ratReader b ∧
      ∀ {L : Type} [Field L] [Finite L] {d : Code L} (r : Reader d), Solvable r b := by
  constructor
  · interval_cases b
    · exact rational_one
    · exact Low.rational_two
    · exact Low.rational_three
    · exact rational_four
  · intro L _ _ d r
    classical
    let := Fintype.ofFinite L
    interval_cases b
    · exact finite_one r
    · exact Low.finite_two r
    · exact Low.finite_three r
    · exact finite_four r

def Classified (r : Reader c) (b : ℕ) : Prop :=
  language r b ∈ NP encBits ∧
  (b ≤ 4 → Solvable r b) ∧
  (5 ≤ b → NPComplete encBits (language r b))

theorem fixed_width_dichotomy (b : ℕ) (hb : 1 ≤ b) :
    Classified ratReader b ∧
    (∀ {L : Type} [Field L] [Finite L] {d : Code L} (r : Reader d), Classified r b) ∧
    (5 ≤ b → ∀ {L : Type} [Field L] {d : Code L} (r : Reader d),
      NPComplete encBits (restrictedLanguage r b)) :=
  ⟨⟨rational_mem_NP b hb,fun h => (fixed_small_in_p b hb h).1,rational_npComplete b⟩,
   fun {_} _ _ {_} r => ⟨finite_mem_NP r b hb,fun h => (fixed_small_in_p b hb h).2 r,finite_npComplete r b⟩,
   fun h {_} _ {_} r => restricted_npComplete r b h⟩

end TTOrder
