module

public import TTOrderMachine.FlatPad.Data
public import TTOrderMachine.Transducer
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain

/-! A reduction on bit strings. The resulting instance accepts
exactly the same axis permutations at the increased width. Invalid
input is passed through unchanged, hence remains invalid. -/

@[expose] public section
namespace TTOrder.FlatPad

open Encoding Cslib.Encoding Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open RawBasis FlatBuild

variable {K : Type} [Field K] {c : Code K} {r : Reader c} {b : ℕ} {e : K ↪ Encoding.Bits}

def padBits (R : Parsing.Letter c) (t : ℕ) (s : Encoding.Bits) : Encoding.Bits :=
  if Parsing.valid R s then Flat.write c (run t true (Parsing.candidate R s)) else s

theorem padBits_time {R : Parsing.Letter c} (h : Parsing.Fast R e) :
    ComputableInPolyTime (fun p : ℕ × Encoding.Bits => padBits R p.1 p.2)
      (encProd encUnary encBits) encBits := by
  have hs := snd encUnary encBits
  have hu := (Parsing.candidate_time h).comp hs
  have hp := run_time (fst encUnary encBits) (const true) hu
  exact ite' ((Parsing.valid_time h).comp hs) ((Flat.write_time e c h.put).comp hp) hs

theorem padBits_decode (R : Parsing.Letter c) (r : Reader c) (t : ℕ) (s : Encoding.Bits) :
    Input.decode r (padBits R t s) = (Input.decode r s).map (input t) := by
  cases hx : Input.decode r s with
  | none =>
    have he : Parsing.valid R s ≠ true := fun h => by
      obtain ⟨_,he⟩ := (Parsing.valid_iff R r s).mp h
      simp [hx] at he
    rw [padBits,ite_eq_right he,hx]
    rfl
  | some X =>
    have hv := (Parsing.valid_iff R r s).mpr ⟨X,hx⟩
    have hp := Parsing.parse_eq_decode R r s
    rw [Parsing.parse,ite_eq_left hv,hx,Option.map_some] at hp
    rw [padBits,ite_eq_left hv,Option.some.inj hp,write_eq,Input.decode_write]
    rfl

theorem language_iff (R : Parsing.Letter c) (r : Reader c) (t b : ℕ) (s : Encoding.Bits) :
    s ∈ language r b ↔ padBits R t s ∈ language r (b+t) := by
  change (∃ X, Input.decode r s = some X ∧ HasOrder X.eval b) ↔
    (∃ X, Input.decode r (padBits R t s) = some X ∧ HasOrder X.eval (b+t))
  rw [padBits_decode]
  constructor
  · rintro ⟨X,hx,ho⟩
    exact ⟨input t X,by rw [hx,Option.map_some],(hasOrder t b X).mpr ho⟩
  · rintro ⟨Y,hy,ho⟩
    obtain ⟨X,hx,rfl⟩ := Option.map_eq_some_iff.mp hy
    exact ⟨X,hx,(hasOrder t b X).mp ho⟩

theorem given_iff (R : Parsing.Letter c) (r : Reader c) (t b : ℕ) (s : Encoding.Bits) (v : List ℕ) :
    (s,v) ∈ given r b ↔ (padBits R t s,v) ∈ given r (b+t) := by
  constructor
  · rintro ⟨X,hx,w,hw,hf⟩
    exact ⟨input t X,by rw [padBits_decode,hx,Option.map_some],w,hw,(fits t b X w).mpr hf⟩
  · rintro ⟨Y,hy,w,hw,hf⟩
    change Input.decode r (padBits R t s) = some Y at hy
    rw [padBits_decode] at hy
    obtain ⟨X,hx,rfl⟩ := Option.map_eq_some_iff.mp hy
    exact ⟨X,hx,w,hw,(fits t b X w).mp hf⟩

theorem const_time {R : Parsing.Letter c} (h : Parsing.Fast R e) (t : ℕ) :
    ComputableInPolyTime (padBits R t) encBits encBits := by
  have hs : ComputableInPolyTime (fun s => s) encBits encBits := id'
  simpa only [Function.comp_def] using (padBits_time h).comp ((const t).prod hs)

theorem reduction {R : Parsing.Letter c} (h : Parsing.Fast R e) (r : Reader c) (t b : ℕ) :
    PolyTimeReducible encBits encBits (language r b) (language r (b+t)) :=
  ⟨padBits R t,const_time h t,language_iff R r t b⟩

theorem transfer {R : Parsing.Letter c} (hr : Parsing.Fast R e) (t : ℕ)
    (h : Searchable r (b+t)) : Searchable r b := by
  obtain ⟨g,hg,hg'⟩ := h
  have ht : ComputableInPolyTime (padBits R t) encBits encBits :=
    const_time hr t
  refine ⟨g ∘ padBits R t,hg.comp ht,fun s hs => (given_iff R r t b s _).mpr ?_⟩
  exact hg' _ ((language_iff R r t b s).mp hs)

variable [DecidableEq K]

theorem searchable (T : RawBasis.Test r b e) (t : ℕ) (h : Searchable r (b+t)) : Searchable r b :=
  transfer T.fast t h

theorem searchable_of_le (T : RawBasis.Test r b e) {a : ℕ} (hb : b ≤ a)
    (h : Searchable r a) : Searchable r b :=
  searchable T (a-b) (by rwa [Nat.add_sub_of_le hb])

theorem solvable_of_four (B : Builder r b e) (h₁ : 1 ≤ b) (h₄ : b ≤ 4)
    (h : Searchable r 4) : Solvable r b :=
  solves B h₁ (searchable_of_le B.toTest h₄ h)

end TTOrder.FlatPad
