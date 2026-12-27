module

public import TTOrder.Algebra.Example.Profiles

/-! In the four-variable example, no order works for either fixed action
with the matrix indices at opposite ends. A single change of type gives
a width-four order in the tensor with a functional label. -/

@[expose] public section
namespace TTOrder

namespace SwitchExample

variable (K : Type) [Field K]

/-- For the dual action, take the first step from the opposite end.
Its complement is the last interior cut in the original orientation. -/
theorem first_rank (d : Bool) (i : Fin 4) :
    cutRank (fixed K d) (insert (.inl i) {.inr d}) = 5 := by
  let S : Finset (Axes Bool) := insert (.inl i) {.inr d}
  have hr : cutRank (fixed K d) S =
      (regular K (mask (insert (.inl i) {.inr false} : Finset (Axes Bool)))).rank := by
    cases d with
    | false => exact fixed_rank K false _ (by simp [S]) (by simp [S])
    | true =>
      rw [← cutRank_compl, fixed_rank K true Sᶜ (by simp [S]) (by simp [S])]
      simp [S,mask,flip]
  rw [hr]
  rcases (by decide : ∀ j : Fin 4, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) i with rfl | rfl | rfl | rfl
  · exact rank_x K
  · exact rank_y K
  · exact rank_w K
  · exact rank_t K

private theorem blocked (d : Bool) :
    ¬ Reach (cutRank (fixed K d)) 4 {.inr d} ({.inr (!d)}ᶜ) := by
  rintro ⟨xs,h⟩
  cases xs with
  | nil =>
    have hm := (h.mem (.inl 0)).mpr (by simp)
    contradiction
  | cons a xs =>
    have hm := (h.mem a).mp List.mem_cons_self
    cases a with
    | inl i =>
      have hg := h.2.2.2 1 (by simp)
      have he : cutRank (fixed K d) (insert (.inl i) {.inr d}) ≤ 4 := by
        simpa [cutAt,Finset.pair_comm (Sum.inr d) (Sum.inl i)] using hg
      rw [first_rank] at he
      contradiction
    | inr l => cases d <;> cases l <;> simp at hm

/-- Both choices of a fixed action fail for every internal ordering. -/
theorem no_fixed (d : Bool) :
    ¬ Reach (cutRank (fixed K d)) 4 {.inr false} ({.inr true}ᶜ) := by
  cases d with
  | false => exact blocked K false
  | true =>
    rintro ⟨xs,h⟩
    apply blocked K true
    exact ⟨xs.reverse,by simpa using walk_reverse h (cutRank_compl (fixed K true))⟩

/-- Including the endpoint axes gives a full permutation of the seven axes. -/
theorem switch_fits :
    Fits (switching K) 4 ([.inr 0] ++ switchOrder ++ [.inr 1]) := by
  have first (i : Label) (hi : cutRank (switching K) {.inr i} ≤ 4) :
      Walk (cutRank (switching K)) 4 ∅ {.inr i} [.inr i] := by
    refine ⟨Finset.empty_subset _,by simp,by simp,?_⟩
    intro t _
    cases t with
    | zero => simpa [cutAt] using (cutRank_empty_le_one (switching K)).trans (by decide : 1 ≤ 4)
    | succ t => simpa [cutAt] using hi
  have h := switch_walk K
  have hl : cutRank (switching K) {.inr 0} ≤ 4 := by simpa [cutAt] using h.2.2.2 0 (by simp)
  have hr : cutRank (switching K) {.inr 1} ≤ 4 := by
    simpa only [h.last,cutRank_compl] using h.2.2.2 switchOrder.length le_rfl
  have ht : Walk (cutRank (switching K)) 4 ({.inr 1}ᶜ) Finset.univ [.inr 1] := by
    simpa using walk_reverse (first _ hr) (cutRank_compl (switching K))
  exact (walk_univ_iff _ (by decide)).mp (walk_append (walk_append (first _ hl) h) ht)

end SwitchExample

open SwitchExample in
/-- The three rank lists of the switching example, the obstruction to
all fixed internal orders, and a successful seven-axis order. -/
theorem switch_example (K : Type) [Field K] :
    profile (fixed K false) {.inr false} fixedOrder = [3,5,4,4,3] ∧
    profile (fixed K true) {.inr false} fixedOrder = [3,4,4,5,3] ∧
    profile (switching K) {.inr 0} switchOrder = [3,4,4,4,4,3] ∧
    (∀ d, ¬ Reach (cutRank (fixed K d)) 4 {.inr false} ({.inr true}ᶜ)) ∧
    Fits (switching K) 4 ([.inr 0] ++ switchOrder ++ [.inr 1]) :=
  ⟨regular_profile K,dual_profile K,switch_profile K,no_fixed K,switch_fits K⟩

end TTOrder
