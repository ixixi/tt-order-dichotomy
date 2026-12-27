module

public import TTOrder.Cost.FlatHigh
public import TTOrderMachine.FlatBook

/-! Size bounds independent of well-formedness of the ground word and
rank answers. The inner loop adds at most one axis to the stored walk.
The outer loop appends at most one trial, itself bounded by the inner loop. -/

@[expose] public section
namespace TTOrder.FlatHigh
open Queue FlatBook Cslib.Encoding Turing.MultiTapeTM ComputableInPolyTime

abbrev stateCode := encProd wordCode wordCode

def tickBudget (g : Word) := 3 * (wordCode g).length

def phaseBudget (g : Word) := 1 + tickBudget g + (g.length-1) * tickBudget g

variable {g G U : Word} {r : Word → ℕ} {i : ℕ} {s : State}

theorem moves_mem (hi : i ∈ moves g r G U) : i ∈ g := by
  rw [moves,List.mem_append,List.mem_reverse] at hi
  exact hi.elim List.mem_of_mem_filter List.mem_of_mem_filter

theorem append_axis (hi : i ∈ g) (s : State) :
    (stateCode (s.1 ++ [i],add g i s.2)).length ≤ (stateCode s).length + tickBudget g := by
  have hx := length_encList_sublist encUnary (List.singleton_sublist.mpr hi)
  have hy : (wordCode (add g i s.2)).length ≤ (wordCode g).length :=
    length_encList_sublist encUnary List.filter_sublist
  simp only [stateCode,length_encProd,wordCode,encList_append,List.length_append,tickBudget]
  unfold wordCode at hy
  omega

theorem tick_size (g : Word) (r : Word → ℕ) (G : Word) (s : State) :
    (stateCode (tick g r G s)).length ≤ (stateCode s).length + tickBudget g := by
  unfold tick
  dsimp only
  split
  · exact Nat.le_add_right ..
  next h =>
    apply append_axis _ s
    apply moves_mem (r := r) (G := G) (U := s.2)
    cases hm : moves g r G s.2 with
    | nil => simp [hm] at h
    | cons i is => exact List.mem_cons_self

theorem inner_size (g : Word) (r : Word → ℕ) (G : Word) (s : State) (n : ℕ) :
    (stateCode (repeatStep (tick g r G) n s)).length ≤
      (stateCode s).length + n * tickBudget g := by
  induction n generalizing s with
  | zero => simp [repeatStep]
  | succ n ih =>
    rw [repeatStep,Nat.succ_mul]
    exact (ih _).trans (by have := tick_size g r G s; omega)

theorem trial_size (hi : i ∈ g) (hs : s ∈ trial g r G U i) :
    (stateCode s).length ≤ phaseBudget g := by
  have h₀ : (stateCode ([i],add g i U)).length ≤ 1 + tickBudget g := by
    have hx := length_encList_sublist encUnary (List.singleton_sublist.mpr hi)
    have hy : (wordCode (add g i U)).length ≤ (wordCode g).length :=
      length_encList_sublist encUnary List.filter_sublist
    rw [stateCode,length_encProd,tickBudget]
    dsimp only
    unfold wordCode at *
    omega
  rw [trial,through] at hs
  dsimp only at hs
  split at hs
  · obtain rfl := List.mem_singleton.mp hs
    exact (inner_size _ _ _ _ _).trans (Nat.add_le_add_right h₀ _)
  contradiction

theorem phase_size (g : Word) (r : Word → ℕ) (G : Word) (s : State) :
    (stateCode (phase g r G s)).length ≤ (stateCode s).length + phaseBudget g := by
  unfold phase
  split
  · exact Nat.le_add_right ..
  cases he : attempts g r G s.2 with
  | nil => simp [List.headD]
  | cons t ts =>
    have ht : t ∈ attempts g r G s.2 := by rw [he]; exact List.mem_cons_self
    obtain ⟨i,hi,hx⟩ := List.mem_flatMap.mp ht
    have hb := trial_size (moves_mem hi) hx
    change (stateCode (s.1 ++ t.1,t.2)).length ≤ _
    simp only [stateCode,length_encProd,wordCode,encList_append,List.length_append] at hb ⊢
    omega

end TTOrder.FlatHigh
