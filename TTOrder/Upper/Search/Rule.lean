module

public import TTOrder.Upper.Search.Choose

/-! Local instructions use only ranks, witnesses of rank, extracted
families, and the recorded tests. They do not ask if the target is
reachable. -/

@[expose] public section
namespace TTOrder.Search

open Finset Product Module Repair
variable {I K : Type} [Fintype I] [DecidableEq I] [Field K]
  {n : I → ℕ} {T : Tensor K n} {J H S : Finset I} {m : Memo I} {k : ℕ}

inductive Rule (T : Tensor K n) (m : Memo I) (J H S : Finset I) (k : ℕ) : Node I → Prop
  | finish (h : S = J ∨ 4 < cutRank T S) : Rule T m J H S k (stop I)
  | last (i : I) (hi : i ∈ S \ J) (hg : cutRank T S ≤ 4)
      (he : partialRank T (S.erase i) Sᶜ = cutRank T (S.erase i)) :
      Rule T m J H S k (step (S.erase i) fun w => {w ++ [i]})
  | split (hkey : Key T J H S k) : Rule T m J H S k (branch J S)
  | reject {L R : Finset I} (hw : Witness T L R S) (hj : J ⊆ L)
      (hn : Window.NoSingle T J S)
      {p : Pivot T (outer T L R S) Sᶜ (cutRank T S)} {F A}
      (hf : UniformFamily p.V (family T L R S) F A) (h : 4 ≤ finrank K A) :
      Rule T m J H S k (stop I)
  | remove {L R : Finset I} (hw : Witness T L R S) (hj : J ⊆ L)
      (hn : Window.NoSingle T J S)
      {p : Pivot T (outer T L R S) Sᶜ (cutRank T S)} {F A}
      (hf : UniformFamily p.V (family T L R S) F A) (ha : finrank K A ≤ 3)
      {Y} (hy : Full hf Y) {Z} (hz : Z ∈ F)
      (hmax : ∀ B ∈ F, (below hf m Y B).card ≤ (below hf m Y Z).card) :
      Rule T m J H S k (step (S \ Z) (trials hf (full_covers hf hy) (lists hf m) Z))
  | restore {L R : Finset I} (hw : Witness T L R S) (hj : J ⊆ L)
      (hn : Window.NoSingle T J S)
      {p : Pivot T (outer T L R S) Sᶜ (cutRank T S)} {F A}
      (hf : UniformFamily p.V (family T L R S) F A) (ha : finrank K A ≤ 3)
      {Y} (hy : Full hf Y) {Z} (hz : Z ∈ F)
      (hmax : ∀ B ∈ F, (below hf m Y B).card ≤ (below hf m Y Z).card)
      {orders} (ho : Short hf orders) :
      Rule T m J H S k (step (S \ Z) (trials hf (full_covers hf hy) orders Z))

variable [Infinite K]

theorem rule_exists (single : ∀ i j, SameComponent T i j) (hj : J ⊆ S)
    (hh : Disjoint S H) (hk : 4 ≤ partialRank T J H + k) (m : Memo I) :
    ∃ a, Rule T m J H S k a := by
  by_cases he : S = J
  · exact ⟨_,.finish (.inl he)⟩
  by_cases hg : cutRank T S ≤ 4
  case neg => exact ⟨_,.finish (.inr (lt_of_not_ge hg))⟩
  by_cases hn : Window.NoSingle T J S
  case neg =>
    unfold Window.NoSingle at hn
    push Not at hn
    obtain ⟨i,hi,_,he⟩ := hn
    exact ⟨_,.last i hi hg he⟩
  obtain ⟨L,R,hjl,hhr,hl,hr,eq,ha,hb⟩ :=
    small_witness (partialRank_sound T) (gain_local T) hj hh
  have hw : Witness T L R S := ⟨hl,hr,eq.symm,hg⟩
  by_cases h : (family T L R S).card < 177
  · exact ⟨_,.split ⟨L,R,hw,hjl,hhr,by omega,by omega,h⟩⟩
  obtain ⟨p⟩ := hw.pivot
  obtain ⟨F,A,hf⟩ := product_extract hw single (le_of_not_gt h) p
  by_cases h₄ : 4 ≤ finrank K A
  · exact ⟨_,.reject hw hjl hn hf h₄⟩
  have h₃ : finrank K A ≤ 3 := by omega
  obtain ⟨Y,hy⟩ := full_exists hf h₃
  have hne : F.Nonempty := card_pos.mp (by rw [hf.card]; unfold familySize; split_ifs <;> decide)
  obtain ⟨Z,hz,hmax⟩ := F.exists_max_image (fun B => (below hf m Y B).card) hne
  exact ⟨_,.remove hw hjl hn hf h₃ hy hz hmax⟩

theorem Rule.sound {a : Node I} (h : Rule T m J H S k a)
    (ht : T ≠ 0) (single : ∀ i j, SameComponent T i j) (hj : J ⊆ S)
    (hm : Ready T m (S \ J).card) :
    Valid (cutRank T) J S a ∧ (1 < a.children.card → Key T J H S k) := by
  cases h with
  | finish he =>
    refine ⟨stop_valid (he.imp_right ?_),by simp [stop]⟩
    exact fun hr ⟨_,hw⟩ => (not_le.mpr hr) (High.walk_finish hw)
  | last i hi hg he =>
    obtain ⟨his,hij⟩ := mem_sdiff.mp hi
    refine ⟨step_valid _ (subset_erase.mpr ⟨hj,hij⟩) (erase_ssubset his)
      (Search.single hj hg hi he).mp ?_,by simp [step]⟩
    intro w hw
    refine ⟨by simp; omega,?_,_,mem_singleton_self _,append_last hg hi hw⟩
    intro u hu
    obtain rfl := mem_singleton.mp hu
    have hc := (append_last hg hi hw).length_bound
    omega
  | split hk =>
    refine ⟨?_,fun _ => hk⟩
    obtain ⟨_,_,hw,_⟩ := hk
    exact branch_valid hj hw.good
  | reject hw hjl hn hf ha =>
    exact ⟨stop_valid (.inr (Window.reject ht hw hjl
      (fun B hb => Window.block_size hw hjl hn B (hf.subset hb)) hf ha)),by simp [stop]⟩
  | remove hw hjl hn hf ha hy hz hmax =>
    exact ⟨delete_largest hf m ht single hw hjl ha hm hn (full_covers hf hy) hz hmax,
      by simp [step]⟩
  | restore hw hjl hn hf ha hy hz hmax ho =>
    exact ⟨delete_with hf m ht single hw hjl ha hm hn (full_covers hf hy) hz hmax _ ho,
      by simp [step]⟩

end TTOrder.Search
