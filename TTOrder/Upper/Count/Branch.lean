module

public import TTOrder.Upper.Count.Code

/-! A finite bound for all branching targets of one interval,
with no uniqueness condition on the witness. -/

@[expose] public section
namespace TTOrder

open Product

variable {I K : Type} [DecidableEq I] [Fintype I] [Field K] [Infinite K]
  {n : I → ℕ} {T : Tensor K n} {J H S : Finset I}

def SmallWitness (T : Tensor K n) (J H S L R : Finset I) : Prop :=
  Witness T L R S ∧ J ⊆ L ∧ H ⊆ R ∧ L.card ≤ J.card + 3 ∧ R.card ≤ H.card + 3

theorem smallWitness_exists (ht : T ≠ 0) (hj : J ⊆ S) (hh : Disjoint S H)
    (hg : cutRank T S ≤ 4) : ∃ L R, SmallWitness T J H S L R := by
  obtain ⟨L,R,hjl,hhr,hl,hr,he,ha,hb⟩ := witness_four (RingHom.id K) ht hj hh hg
  exact ⟨L,R,⟨hl,hr,he.symm,hg⟩,hjl,hhr,ha,hb⟩

theorem branching_bound (T : Tensor K n) (J H : Finset I) (C : Finset (Finset I))
    (hc : ∀ S ∈ C, ∃ L R, SmallWitness T J H S L R ∧ (family T L R S).card < 177) :
    C.card ≤ (Fintype.card I + 1) ^ 182 := by
  refine Count.cuts_bound (test T) J H 3 3 176 C ?_
  intro S hs
  obtain ⟨L,R,⟨hw,hj,hh,hl,hr⟩,hm⟩ := hc S hs
  exact ⟨L,R,hw.follows,hj,hh,hl,hr,Nat.le_of_lt_succ hm⟩

end TTOrder
