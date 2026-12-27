module

public import TTOrderMachine.Checked
public import TTOrder.Cost.Fixed.Codec.Reverse
public import CslibFrontier.Computability.Complexity.Classes.NP.Witness

/-! For each fixed threshold, the alphabet, transitions, accepting
states and code words are constants of the verifier. -/

@[expose] public section
namespace TTOrder

open Cslib.Encoding Cslib.Complexity Fixed

variable {K : Type} [Field K] {c : Encoding.Code K}

theorem restricted_mem_NP (r : Encoding.Reader c) (b : ℕ) (hb : 5 ≤ b) :
    restrictedLanguage r b ∈ NP encBits := by
  refine mem_NP_of_check (p := witnessBound (b-3) (b+1)) (witnessDecoder (b-3) (b+1))
    (check_time c b) (Fixed.sound r b hb) ?_
  rintro x ⟨X,hx,hs,ho⟩
  obtain ⟨u,hl,hu⟩ := pack_write c X (by have := hs.1; omega) hs.2.1 hs.2.2.1 hs.2.2.2.1
  have he : x = pack c u := ((Encoding.Input.decode_iff r).mp hx).trans hu.symm
  subst x
  obtain ⟨p,hp⟩ := (Fixed.pack_iff r b hb u (hl.symm ▸ hs.1)).mp ⟨X,hx,hs,ho⟩
  have h : Fixed.check c b (pack c u,(u,p)) = true := by simp [Fixed.check,hp]
  exact ⟨(u,p),h,length_of_check b _ _ h⟩

theorem restricted_npComplete (r : Encoding.Reader c) (b : ℕ) (hb : 5 ≤ b) :
    NPComplete encBits (restrictedLanguage r b) :=
  ⟨restricted_mem_NP r b hb,restricted_hard r b hb⟩

open scoped Classical in
open ThreePartitionCompat Turing.MultiTapeTM in
/-- Saving one state at target width 5+t. Both reductions use the same map.
For each source string a single optimal order works over every field, after
identifying the decoded positions with the axes of the packing instance. -/
theorem saving_one_state (t : ℕ) :
    (∀ (F : Type) [Field F] (code : Encoding.Code F) (r : Encoding.Reader code),
      NPHard encBits (language r (5+t)) ∧
      NPComplete encBits (restrictedLanguage r (5+t)) ∧
      ComputableInPolyTime (hardMap code t) encBits encBits ∧
      ∀ s : Encoding.Bits,
        (hardMap code t s).length ≤ max (13*s.length) 296 * ClockBits.budget code t + 3 ∧
        (s ∈ unaryLanguage ↔ hardMap code t s ∈ language r (5+t)) ∧
        (s ∈ unaryLanguage ↔ hardMap code t s ∈ restrictedLanguage r (5+t))) ∧
    ∀ s : Encoding.Bits,
      let J := (Unary.total s).val
      let a := if ∃ f, Packing J f then 5+t else 6+t
      ∃ w : List (Axis J), ∀ (F : Type) [Field F] (code : Encoding.Code F) (r : Encoding.Reader code),
        ∃ X : Encoding.Input F, ∃ e : Fin X.d ≃ Axis J,
          Encoding.Input.decode r (hardMap code t s) = some X ∧
          (List.finRange X.d).map e = inputOrder J ∧ Supplied (5+t) X ∧
          Fits X.eval a (w.map e.symm) ∧ Optimum X.eval a := by
  constructor
  · intro F _ code r
    refine ⟨hard_of_three_partition r _ (Nat.le_add_right 5 t),
      restricted_npComplete r _ (Nat.le_add_right 5 t), hardMap_time code t, fun s =>
      ⟨?_, hardMap_iff r t s, hardMap_restricted_iff r t s⟩⟩
    rw [hardMap_eq]
    exact (Path.concrete_unary r s t).1
  · intro s
    exact decoded_hardMap s t

end TTOrder
