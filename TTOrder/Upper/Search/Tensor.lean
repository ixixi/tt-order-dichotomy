module

public import TTOrder.Upper.Search.Node
public import TTOrder.Upper.Repair

/-! Derive local rules from the tensor itself. The only branching
case keeps its short witness, for counting across all targets. -/

@[expose] public section
namespace TTOrder.Search

open Finset Product

variable {I K : Type} [Fintype I] [DecidableEq I] [Field K] [Infinite K]
  {n : I → ℕ} {T : Tensor K n} {J H S : Finset I}

def Key (T : Tensor K n) (J H S : Finset I) (m : ℕ) : Prop :=
  ∃ L R, Witness T L R S ∧ J ⊆ L ∧ H ⊆ R ∧ L.card ≤ J.card + m ∧
    R.card ≤ H.card + m ∧ (family T L R S).card < 177

theorem local_rule (ht : T ≠ 0) (single : ∀ i j, SameComponent T i j) (hj : J ⊆ S)
    (hh : Disjoint S H) {m : ℕ} (hm : 4 ≤ partialRank T J H + m) :
    ∃ a : Node I, Valid (cutRank T) J S a ∧ (1 < a.children.card → Key T J H S m) := by
  by_cases hj' : S = J
  · exact ⟨stop I,stop_valid (.inl hj'),by simp [stop]⟩
  by_cases hg : cutRank T S ≤ 4
  case neg =>
    have no : ¬Reach (cutRank T) 4 J S := fun ⟨_,h⟩ => hg (High.walk_finish h)
    exact ⟨stop I,stop_valid (.inr no),by simp [stop]⟩
  by_cases hn : Window.NoSingle T J S
  case neg =>
    unfold Window.NoSingle at hn
    push Not at hn
    obtain ⟨i,hi,_,he⟩ := hn
    obtain ⟨his,hij⟩ := mem_sdiff.mp hi
    let f (w : List I) : Finset (List I) := {w ++ [i]}
    refine ⟨step (S.erase i) f,step_valid f (subset_erase.mpr ⟨hj,hij⟩) (erase_ssubset his)
      (Search.single hj hg hi he).mp ?_,by simp [step]⟩
    intro w hw
    refine ⟨by simp [f]; omega,?_,_,mem_singleton_self _,append_last hg hi hw⟩
    intro u hu
    obtain rfl := mem_singleton.mp hu
    have hc := (append_last hg hi hw).length_bound
    omega
  obtain ⟨L,R,hjl,hhr,hl,hr,he,ha,hb⟩ :=
    small_witness (partialRank_sound T) (gain_local T) hj hh
  have hw : Witness T L R S := ⟨hl,hr,he.symm,hg⟩
  by_cases hsmall : (family T L R S).card < 177
  · exact ⟨branch J S,branch_valid hj hg,fun _ => ⟨L,R,hw,hjl,hhr,by omega,by omega,hsmall⟩⟩
  obtain ⟨_,_,_,_,h⟩ := large_family_step ht hw hjl hn single (le_of_not_gt hsmall)
  rcases h with ⟨_,no⟩|⟨_,Z,_,hz,hz',hi,f,hf⟩
  · exact ⟨stop I,stop_valid (.inr no),by simp [stop]⟩
  · exact ⟨_,step_valid f hz hz' hi.mp hf,by simp [step]⟩

theorem key_bound (T : Tensor K n) (J H : Finset I) (m : ℕ) (C : Finset (Finset I))
    (h : ∀ S ∈ C, Key T J H S m) :
    C.card ≤ (Fintype.card I + 1)^(m + m + 176) := by
  refine Count.cuts_bound (test T) J H m m 176 C ?_
  intro S hs
  obtain ⟨L,R,hw,hj,hh,hl,hr,hm⟩ := h S hs
  exact ⟨L,R,hw.follows,hj,hh,hl,hr,Nat.le_of_lt_succ hm⟩

end TTOrder.Search
