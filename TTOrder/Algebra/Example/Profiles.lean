module

public import TTOrder.Algebra.Example.Tensor
public import TTOrder.Walk

/-! All displayed ranks are ranks of actual prefix cuts. -/

@[expose] public section
namespace TTOrder.SwitchExample

def fixedOrder : List (Axes Bool) := [.inl 0,.inl 1,.inl 2,.inl 3]
def switchOrder : List (Axes Label) := [.inl 0,.inl 1,.inr 2,.inl 2,.inl 3]

variable {I F : Type} [Fintype I] [DecidableEq I] [Field F] {n : I → ℕ}

/-- Include both endpoint cuts in the rank list for an internal walk. -/
noncomputable def profile (T : Tensor F n) (J : Finset I) (xs : List I) :=
  (List.range (xs.length + 1)).map fun i => cutRank T (cutAt J xs i)

omit [Fintype I] in
theorem profile_mem (T : Tensor F n) (J : Finset I) (xs : List I) {i : ℕ} (hi : i ≤ xs.length) :
    cutRank T (cutAt J xs i) ∈ profile T J xs :=
  List.mem_map.mpr ⟨i,List.mem_range.mpr (by omega),rfl⟩

variable (K : Type) [Field K]

private theorem fixed_profile_eq (d : Bool) :
    profile (fixed K d) {.inr false} fixedOrder =
    (List.range (fixedOrder.length + 1)).map fun i =>
      let s := mask (cutAt {.inr false} fixedOrder i)
      (regular K (if d then flip s else s)).rank := by
  apply List.map_congr_left
  intro i _
  apply fixed_rank
  · exact Finset.mem_union_left _ (Finset.mem_singleton_self _)
  · intro h
    have h' := (Finset.mem_union.mp h).resolve_left (by decide)
    have := (List.take_sublist i fixedOrder).subset (List.mem_toFinset.mp h')
    simp [fixedOrder] at this

theorem regular_profile : profile (fixed K false) {.inr false} fixedOrder = [3,5,4,4,3] := by
  rw [fixed_profile_eq]
  change [(regular K empty).rank,(regular K x).rank,(regular K xy).rank,
    (regular K (flip t)).rank,(regular K (flip empty)).rank] = _
  rw [rank_empty,rank_x,rank_xy,rank_xyw,rank_all]

theorem dual_profile : profile (fixed K true) {.inr false} fixedOrder = [3,4,4,5,3] := by
  rw [fixed_profile_eq]
  change [(regular K (flip empty)).rank,(regular K (flip x)).rank,(regular K (flip xy)).rank,
    (regular K t).rank,(regular K empty).rank] = _
  rw [rank_all,rank_ywt,rank_wt,rank_t,rank_empty]

theorem switch_profile : profile (switching K) {.inr 0} switchOrder = [3,4,4,4,4,3] := by
  have he : profile (switching K) {.inr 0} switchOrder =
      (List.range (switchOrder.length + 1)).map fun i =>
        let S := cutAt {.inr 0} switchOrder i
        (regular K (if Sum.inr 2 ∈ S then mask S else flip (mask S))).rank := by
    apply List.map_congr_left
    intro i _
    apply switching_rank
    · exact Finset.mem_union_left _ (Finset.mem_singleton_self _)
    · intro h
      have h' := (Finset.mem_union.mp h).resolve_left (by decide)
      have := (List.take_sublist i switchOrder).subset (List.mem_toFinset.mp h')
      simp [switchOrder] at this
  rw [he]
  change [(regular K (flip empty)).rank,(regular K (flip x)).rank,(regular K (flip xy)).rank,
    (regular K xy).rank,(regular K (flip t)).rank,(regular K (flip empty)).rank] = _
  rw [rank_all,rank_ywt,rank_wt,rank_xy,rank_xyw]

theorem switch_walk : Walk (cutRank (switching K)) 4 {.inr 0} ({.inr 1}ᶜ) switchOrder := by
  refine ⟨by decide,by decide,by decide,?_⟩
  intro i hi
  have h := profile_mem (switching K) {.inr 0} switchOrder hi
  rw [switch_profile] at h
  simp at h
  omega

end TTOrder.SwitchExample
