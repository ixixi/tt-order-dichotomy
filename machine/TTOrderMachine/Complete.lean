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

end TTOrder
