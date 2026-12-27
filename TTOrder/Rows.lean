module

public import TTOrder.TT

/-! The candidate-row step of reconstruction. Extending a spanning set by
one physical index suffices, even if the original span was redundant. -/

@[expose] public section
namespace TTOrder

variable {I K : Type} [DecidableEq I] [Field K] {n : I → ℕ} {J : Finset I} {i : I}

/-- Fill the newly read coordinate and retain the remaining suffix. -/
def fixSlice (J : Finset I) (i : I) (v : Fin (n i))
    (b : OtherCells n (insert i J)) : OtherCells n J :=
  fun j => if h : j.val = i then Fin.cast (congrArg n h.symm) v
    else b ⟨j,fun e => (Finset.mem_insert.mp e).elim h j.property⟩

theorem extend_row (T : Tensor K n) (a : Cells n J) (v : Fin (n i)) :
    (flatten T (insert i J)).row (addCell i a v) =
      LinearMap.funLeft K K (fixSlice J i v) ((flatten T J).row a) := by
  funext b
  change flatten T (insert i J) (addCell i a v) b = flatten T J a (fixSlice J i v b)
  simp only [flatten, Matrix.of_apply]
  congr 1
  funext j
  by_cases h : j ∈ J
  · simp [h,addCell]
  by_cases hj : j = i
  · subst j; simp [h,addCell,fixSlice]
  simp [h,hj,fixSlice]

theorem addCell_surjective (n : I → ℕ) (J : Finset I) (i : I) :
    Function.Surjective (fun a : Cells n J × Fin (n i) => addCell i a.1 a.2) := by
  intro x
  refine ⟨(fun j => x ⟨j, Finset.mem_insert_of_mem j.property⟩,
    x ⟨i,Finset.mem_insert_self _ _⟩),?_⟩
  funext j
  obtain ⟨j,hj⟩ := j
  by_cases h : j ∈ J
  · simp [addCell,h]
  have e := (Finset.mem_insert.mp hj).resolve_right h
  subst j
  simp [addCell,h]

open Submodule

theorem extend_span (T : Tensor K n) {p : ℕ} (a : Fin p → Cells n J)
    (ha : span K (Set.range ((flatten T J).row ∘ a)) = span K (Set.range (flatten T J).row))
    (i : I) :
    span K (Set.range (fun j : Fin p × Fin (n i) =>
      (flatten T (insert i J)).row (addCell i (a j.1) j.2))) =
      span K (Set.range (flatten T (insert i J)).row) := by
  apply le_antisymm
  · apply Submodule.span_mono
    rintro _ ⟨j,rfl⟩
    exact ⟨_,rfl⟩
  · apply Submodule.span_le.mpr
    rintro _ ⟨x,rfl⟩
    obtain ⟨⟨y,v⟩,rfl⟩ := addCell_surjective n J i x
    dsimp only
    rw [extend_row]
    let f := LinearMap.funLeft K K (fixSlice J i v)
    have hm : (flatten T J).row y ∈ span K (Set.range ((flatten T J).row ∘ a)) := by
      rw [ha]
      exact Submodule.subset_span ⟨_,rfl⟩
    have hx := Submodule.mem_map_of_mem (f := f) hm
    rw [Submodule.map_span] at hx
    refine Submodule.span_mono (R := K) ?_ hx
    rintro _ ⟨_,⟨j,rfl⟩,rfl⟩
    exact ⟨(j,v),extend_row T (a j) v⟩

variable [Fintype I]

/-- Only p times the physical dimension many candidate rows have to be tested. -/
theorem candidate_rank (T : Tensor K n) {p : ℕ} (a : Fin p → Cells n J)
    (ha : span K (Set.range ((flatten T J).row ∘ a)) = span K (Set.range (flatten T J).row))
    (i : I) :
    ((flatten T (insert i J)).submatrix (fun j : Fin p × Fin (n i) => addCell i (a j.1) j.2)
      id).rank = cutRank T (insert i J) := by
  unfold cutRank
  rw [← Matrix.finrank_span_range_row, ← Matrix.finrank_span_range_row (flatten T _)]
  exact congrArg (fun s : Submodule K (OtherCells n (insert i J) → K) => Module.finrank K s)
    (extend_span T a ha i)

end TTOrder
