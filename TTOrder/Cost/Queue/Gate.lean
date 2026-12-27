module

public import TTOrder.Cost.Queue.Assemble

/-! Row instructions expressed in global axis numbers. The projection
case uses an equality of ranks strictly below the cap. -/

@[expose] public section
namespace TTOrder.Queue

open Finset Search

def halt : Instruction := ⟨[],fun _ => []⟩

def dropOne (S : Word) (i : ℕ) := minus S [i]

def appendOne (S : Word) (i : ℕ) : Instruction :=
  ⟨[dropOne S i],fun w => [w ++ [i]]⟩

def branchAll (J S : Word) : Instruction :=
  ⟨(minus S J).map (dropOne S),fun w => (minus S J).map (fun i => w ++ [i])⟩

def eligible (g : Word) (r : FlatBook.Ask) (S : Word) (i : ℕ) :=
  let U := dropOne S i
  allowed g r U && decide (FlatBook.cut g r U = FlatBook.test r U (FlatBook.neg g S))

def lasts (g : Word) (r : FlatBook.Ask) (J S : Word) :=
  (minus S J).filter (eligible g r S)

def gate (g : Word) (r : FlatBook.Ask) (J S : Word) (cont : Instruction) :=
  if decide (S = J) || !allowed g r S then halt
  else if decide (lasts g r J S = []) then cont
  else appendOne S ((lasts g r J S).getD 0 0)

variable {I K : Type} [DecidableEq I] [Fintype I] [Field K] {n : I → ℕ}
  {v : View I} {T : Tensor K n} {k : ℕ} {r : FlatBook.Ask}
  {J S H : Finset I} {m : Memo I}

omit [Fintype I] in
theorem drop_eq (v : View I) (S : Finset I) (i : I) :
    dropOne (v.key S) (v.name i) = v.key (S.erase i) := by
  rw [dropOne,← FlatBook.singleton v i,v.minus_eq,sdiff_singleton_eq_erase]

omit [Fintype I] in
theorem key_member (v : View I) (S : Finset I) {x : ℕ} (hx : x ∈ v.key S) :
    ∃ i ∈ S, v.name i = x := by
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hx
  exact ⟨i,of_decide_eq_true (List.mem_filter.mp hi).2,rfl⟩

omit [Fintype I] in
theorem halt_match : Match v T J halt (stop I) :=
  ⟨by simp [halt,stop],by simp [stop]⟩

omit [Fintype I] in
theorem append_match (i : I) : Match v T J (appendOne (v.key S) (v.name i))
    (step (S.erase i) fun w => {w ++ [i]}) := by
  constructor
  · simp [appendOne,drop_eq,step,eq_comm]
  intro Y _ w _ z hz
  have he : z = w ++ [i] := mem_singleton.mp hz
  simp [appendOne,he]

omit [Fintype I] in
theorem branch_match : Match v T J (branchAll (v.key J) (v.key S)) (branch J S) := by
  constructor
  · intro y
    simp only [branchAll,v.minus_eq,List.mem_map,branch]
    constructor
    · rintro ⟨x,hx,rfl⟩
      obtain ⟨i,hi,rfl⟩ := key_member v _ hx
      exact ⟨S.erase i,mem_image_of_mem _ hi,(drop_eq ..).symm⟩
    · rintro ⟨Y,hY,rfl⟩
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hY
      exact ⟨v.name i,(v.mem _ _).mpr hi,drop_eq v S i⟩
  intro Y _ w _ z hz
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hz
  simp only [branchAll,v.minus_eq,List.mem_map]
  exact ⟨v.name i,(v.mem _ _).mpr hi,by simp⟩

theorem lasts_iff (h : FlatBook.Accurate v T r) (i : I) :
    v.name i ∈ lasts v.ground r (v.key J) (v.key S) ↔
    i ∈ S \ J ∧ cutRank T (S.erase i) ≤ 4 ∧
      partialRank T (S.erase i) Sᶜ = cutRank T (S.erase i) := by
  change v.name i ∈ lasts (FlatBook.ground v) r _ _ ↔ _
  rw [lasts,v.minus_eq,List.mem_filter,v.mem]
  simp only [eligible,drop_eq,Bool.and_eq_true,decide_eq_true_eq,
    FlatBook.neg_key,h.test_key,h.cut_key,allowed]
  unfold Product.test capTest
  apply and_congr_right
  intro _
  constructor <;> rintro ⟨hx,hy⟩ <;> constructor <;> omega

theorem gate_spec (h : FlatBook.Accurate v T r) (cont : Instruction)
    (hc : cutRank T S ≤ 4 → Window.NoSingle T J S →
      ∃ b, Rule T m J H S k b ∧ Match v T J cont b) :
    ∃ b, Rule T m J H S k b ∧
      Match v T J (gate v.ground r (v.key J) (v.key S) cont) b := by
  rw [gate]
  split
  · next he =>
      simp only [Bool.or_eq_true,decide_eq_true_eq,v.inj.eq_iff,Bool.not_eq_true',
        ← Bool.not_eq_true,allowed_eq h,not_le] at he
      exact ⟨_,.finish he,halt_match⟩
  · next he =>
      have hg := (allowed_eq h S).mp (by by_contra hz; simp [hz] at he)
      split
      · next hz =>
          apply hc hg
          intro i hi ha heq
          have hm := (lasts_iff h (J := J) (S := S) i).mpr ⟨hi,ha,heq⟩
          rw [of_decide_eq_true hz] at hm
          contradiction
      · next hn =>
          have hne : lasts v.ground r (v.key J) (v.key S) ≠ [] := mt decide_eq_true hn
          have hm := List.getElem_mem (l := lasts v.ground r (v.key J) (v.key S))
            (n := 0) (List.length_pos_iff.mpr hne)
          rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem (List.length_pos_iff.mpr hne),
            Option.getD_some]
          obtain ⟨i,hi,heq⟩ := key_member v _ (by
            have hh := (List.mem_filter.mp hm).1
            rw [v.minus_eq] at hh
            exact hh)
          rw [← heq] at hm ⊢
          exact ⟨_,.last i hi hg ((lasts_iff h _).mp hm).2.2,append_match i⟩

end TTOrder.Queue
