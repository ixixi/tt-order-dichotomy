module

public import TTOrderMachine.Complete
public import TTOrderMachine.LocalTime
public import TTOrderMachine.LocalLength
public import TTOrder.Cost.Local.Complete

/-! The width and coefficient system are fixed. The train given by a
bit string may have arbitrarily large dimensions and internal bonds. -/

@[expose] public section
namespace TTOrder

open Cslib.Encoding Cslib.Complexity
open Local

theorem rational_mem_NP (b : ℕ) (hb : 1 ≤ b) :
    language Encoding.ratReader b ∈ NP encBits := by
  refine mem_NP_of_check (p := rationalBound (b+1)) (rational_decoder (b+1))
    (rational_check_time (b+1)) (check_sound Encoding.ratReader b) ?_
  intro s hs
  obtain ⟨z,hc,hz⟩ := rational_full hb hs
  exact ⟨z,hc,rational_length hc hz⟩

theorem rational_npComplete (b : ℕ) (hb : 5 ≤ b) :
    NPComplete encBits (language Encoding.ratReader b) :=
  ⟨rational_mem_NP b (by omega),hard_of_three_partition _ b hb⟩

variable {K : Type} [Field K] [Finite K] {c : Encoding.Code K}

theorem finite_mem_NP (r : Encoding.Reader c) (b : ℕ) (hb : 1 ≤ b) :
    language r b ∈ NP encBits := by
  classical
  let : Fintype K := Fintype.ofFinite K
  refine mem_NP_of_check (p := finiteBound K (b+1)) (finite_decoder K (b+1))
    (finite_check_time c (b+1)) (check_sound r b) ?_
  intro s hs
  obtain ⟨z,hc,hz⟩ := field_full r hb hs
  exact ⟨z,hc,finite_length hc hz⟩

theorem finite_npComplete (r : Encoding.Reader c) (b : ℕ) (hb : 5 ≤ b) :
    NPComplete encBits (language r b) :=
  ⟨finite_mem_NP r b (by omega),hard_of_three_partition _ b hb⟩

end TTOrder
