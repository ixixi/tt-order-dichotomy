module

public import TTOrder.Upper.Count.Branch
public import TTOrder.Upper.Sides.Laminar

/-! Within an interval of minimum boundary rank two, two extra names
per side suffice. The sum over interiors then has the same polynomial
degree as the root. -/

@[expose] public section
namespace TTOrder

open Finset Product

variable {I K : Type} [Fintype I] [DecidableEq I] [Field K] [Infinite K]
  {n : I → ℕ} {T : Tensor K n} {B J H S : Finset I}

def InnerWitness (T : Tensor K n) (J H S L R : Finset I) : Prop :=
  Witness T L R S ∧ J ⊆ L ∧ H ⊆ R ∧ L.card ≤ J.card + 2 ∧ R.card ≤ H.card + 2

theorem innerWitness_exists (hb : RankBoundary T 2 B J H) (h : LinkedAt T 2)
    (hj : J ⊆ S) (hh : Disjoint S H) (hg : cutRank T S ≤ 4) :
    ∃ L R, InnerWitness T J H S L R := by
  obtain ⟨L,R,hjl,hhr,hl,hr,he,ha,hb'⟩ :=
    small_witness (partialRank_sound T) (gain_local T) hj hh
  have h2 := h hb.left hb.right hb.disjoint
  exact ⟨L,R,⟨hl,hr,he.symm,hg⟩,hjl,hhr,by omega,by omega⟩

omit [Infinite K] in
theorem InnerWitness.small {L R : Finset I} (hw : InnerWitness T J H S L R) :
    SmallWitness T J H S L R := by
  obtain ⟨h,hj,hh,ha,hb⟩ := hw
  exact ⟨h,hj,hh,by omega,by omega⟩

theorem inner_branching_bound (T : Tensor K n) (J H : Finset I) (C : Finset (Finset I))
    (hc : ∀ S ∈ C, ∃ L R, InnerWitness T J H S L R ∧ (family T L R S).card < 177) :
    C.card ≤ (Fintype.card I + 1) ^ 180 := by
  refine Count.cuts_bound (test T) J H 2 2 176 C ?_
  intro S hs
  obtain ⟨L,R,⟨hw,hj,hh,hl,hr⟩,hm⟩ := hc S hs
  exact ⟨L,R,hw.follows,hj,hh,hl,hr,Nat.le_of_lt_succ hm⟩

theorem total_branching_bound (T : Tensor K n) (root interiors : Finset (Finset I))
    (left right : Finset I → Finset I) (targets : Finset I → Finset (Finset I))
    (hs : ∀ B ∈ interiors, StrongSide T 2 B)
    (hr : ∀ S ∈ root, ∃ L R, SmallWitness T ∅ ∅ S L R ∧ (family T L R S).card < 177)
    (ht : ∀ B ∈ interiors, ∀ S ∈ targets B,
      ∃ L R, InnerWitness T (left B) (right B) S L R ∧ (family T L R S).card < 177) :
    root.card + ∑ B ∈ interiors, (targets B).card ≤
    (Fintype.card I + 1)^182 + (4 * Fintype.card I - 6) * (Fintype.card I + 1)^180 := by
  refine Nat.add_le_add (branching_bound T _ _ _ hr) ?_
  calc
    _ ≤ ∑ _B ∈ interiors, (Fintype.card I + 1)^180 :=
      sum_le_sum fun B hB => inner_branching_bound T _ _ _ (ht B hB)
    _ = interiors.card * (Fintype.card I + 1)^180 := by rw [sum_const,smul_eq_mul]
    _ ≤ _ := Nat.mul_le_mul_right _ (strong_count interiors hs)

end TTOrder
