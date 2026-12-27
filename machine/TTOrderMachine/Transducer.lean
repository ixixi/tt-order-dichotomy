module

public import TTOrderMachine.Reconstruct
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain

/-! From a deterministic order algorithm to a transducer for both
outputs. A single failure symbol covers malformed inputs and no instances. -/

@[expose] public section
namespace TTOrder.FlatBuild

open Encoding RawBasis Cslib.Encoding Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

variable {K : Type} [Field K] {c : Code K} {r : Reader c} {b : ℕ} {e : K ↪ Encoding.Bits}

def Searchable (r : Reader c) (b : ℕ) : Prop :=
  ∃ g : Encoding.Bits → Path, ComputableInPolyTime g encBits (encList encUnary) ∧
    ∀ s ∈ language r b, (s,g s) ∈ given r b

abbrev Answer := Path × Encoding.Bits
abbrev encAnswer := encProd (encList encUnary) encBits

def Solvable (r : Reader c) (b : ℕ) : Prop :=
  language r b ∈ P encBits ∧
    ∃ f : Encoding.Bits → Option Answer, ComputableInPolyTime f encBits (encSilentOption encAnswer) ∧
      (∀ s, f s = none ↔ s ∉ language r b) ∧
      ∀ s y, f s = some y → ∃ X, Input.decode r s = some X ∧
        ∃ v : List (Fin X.d), v.map Fin.val = y.1 ∧ Fits X.eval b v ∧ Represents r X b v y.2

variable [DecidableEq K]

theorem solves (B : Builder r b e) (hb : 1 ≤ b) (h : Searchable r b) : Solvable r b := by
  obtain ⟨g,hg,hok⟩ := h
  obtain ⟨t,ht,he⟩ := B.toTest.given_mem hb
  let p := fun s : Encoding.Bits => (s,g s)
  have hp : ComputableInPolyTime p encBits encPair := id'.prod hg
  have ha (s) : s ∈ language r b ↔ t (p s) = true := by
    rw [← he]
    constructor
    · exact hok s
    · rintro ⟨X,hx,v,_,hv⟩
      exact ⟨X,hx,v,hv⟩
  refine ⟨⟨_,ht.comp hp,ha⟩,fun s => if t (p s) then some (g s,emit B (p s)) else none,
    ite' (ht.comp hp) ((optionSome _).comp (hg.prod ((emit_time B).comp hp))) (const none),?_,?_⟩
  · intro s
    rw [ha]
    cases h : t (p s) <;> simp [h]
  · intro s y hy
    change (if t (p s) then some (g s,emit B (p s)) else none) = some y at hy
    split at hy
    · rename_i hh
      obtain ⟨X,hx,v,hv,hfit⟩ := hok s ((ha s).mpr hh)
      obtain rfl := Option.some.inj hy
      refine ⟨X,hx,v,hv,hfit,?_⟩
      change v.map Fin.val = g s at hv
      change Represents r X b v (emit B (s,g s))
      rw [← hv]
      exact emit_spec B hb hx hfit
    · contradiction

theorem identity_order (B : Builder r 1 e) : Searchable r 1 := by
  refine ⟨_,range.comp ((length_list _).comp (Parsing.candidate_time B.fast)),?_⟩
  rintro s ⟨X,hx,h⟩
  refine ⟨X,hx,List.finRange X.d,?_,List.nodup_finRange _,List.toFinset_finRange _,
    fun _ _ _ => (width_one _).mp h _⟩
  change (List.finRange X.d).map Fin.val =
    List.range (Parsing.candidate B.letter s).length
  rw [(decoded B.toTest hx).2,Flat.length,List.length_finRange,Fixed.range_pos]

theorem rational_one : Solvable ratReader 1 :=
  solves (builderQ 1) le_rfl (identity_order (builderQ 1))

theorem finite_one [Fintype K] (r : Reader c) : Solvable r 1 :=
  solves (builderF r 1) le_rfl (identity_order (builderF r 1))

end TTOrder.FlatBuild
