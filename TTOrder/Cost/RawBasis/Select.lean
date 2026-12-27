module

public import TTOrder.Cost.RawBasis

/-! Select original rows at the indices where the prefix rank increases.
The procedure works on arbitrary lists, padding short rows with zeros. -/

@[expose] public section
namespace TTOrder.RawBasis

variable {K : Type} [Field K] (A : List (List K)) (n : ℕ)

def view (n : ℕ) (v : List K) : Fin n → K := fun i => v.getD i.val 0

def space : Submodule K (Fin n → K) := Submodule.span K (view n '' {v | v ∈ A})

theorem dimension : Module.finrank K (space A n) = (matrix A n).rank := by
  rw [← Matrix.finrank_span_range_row]
  have h : view n '' {v | v ∈ A} = Set.range (matrix A n).row := by
    ext x
    constructor
    · rintro ⟨v,hv,rfl⟩
      obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hv
      exact ⟨i, by ext; simp [matrix,Matrix.row,view,List.getD_eq_getElem?_getD]⟩
    · rintro ⟨i,rfl⟩
      exact ⟨A.get i,List.get_mem _ _,by ext; simp [matrix,Matrix.row,view,List.getD_eq_getElem?_getD]⟩
  rw [space,h]

theorem space_mono {B : List (List K)} (h : A ⊆ B) : space A n ≤ space B n :=
  Submodule.span_mono (Set.image_mono (show {v | v ∈ A} ⊆ {v | v ∈ B} from fun _ hv => h hv))

theorem mem_space {v : List K} (h : v ∈ A) : view n v ∈ space A n :=
  Submodule.subset_span ⟨v,h,rfl⟩

noncomputable def raises (i : ℕ) : Bool :=
  decide ((matrix (A.take i) n).rank < (matrix (A.take (i+1)) n).rank)

noncomputable def first (k : ℕ) :=
  ((List.range k).filter (raises A n)).map (fun i => A.getD i [])

noncomputable def select := first A n A.length

theorem selected : select A n ⊆ A := by
  intro v hv
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hv
  have h := List.mem_range.mp (List.mem_filter.mp hi).1
  simp [List.getD_eq_getElem?_getD,h]

theorem first_spec (k : ℕ) (hk : k ≤ A.length) :
    (first A n k).length ≤ (matrix (A.take k) n).rank ∧
    space (A.take k) n ≤ space (first A n k) n := by
  induction k with
  | zero => simp [first]
  | succ k ih =>
    obtain ⟨hl,hs⟩ := ih (by omega)
    have hm : space (A.take k) n ≤ space (A.take (k+1)) n :=
      by rw [List.take_succ_eq_append_getElem hk]; exact space_mono _ _ (List.subset_append_left _ _)
    have hstep : first A n (k+1) = first A n k ++
        (if raises A n k then [A[k]] else []) := by
      simp only [first,List.range_succ,List.filter_append,List.map_append]
      cases h : raises A n k <;> simp [h,List.getD_eq_getElem?_getD,show k < A.length from hk]
    rw [hstep]
    by_cases h : (matrix (A.take k) n).rank < (matrix (A.take (k+1)) n).rank
    · rw [ite_eq_left (show raises A n k = true from decide_eq_true h)]
      refine ⟨by simp; omega,?_⟩
      rw [List.take_succ_eq_append_getElem hk]
      apply Submodule.span_le.mpr
      rintro _ ⟨v,hv,rfl⟩
      rcases List.mem_append.mp hv with ha|ha
      · exact space_mono _ _ (List.subset_append_left _ _) (hs (mem_space _ _ ha))
      · exact mem_space _ _ (List.mem_append_right _ ha)
    · rw [ite_eq_right (show ¬ raises A n k = true by simpa [raises] using h), List.append_nil]
      rw [← dimension,← dimension] at h
      have he := Submodule.eq_of_le_of_finrank_le hm (le_of_not_gt h)
      rw [← dimension] at hl ⊢
      rwa [← he, and_iff_left hs]

theorem count : (select A n).length ≤ n := by
  exact (first_spec A n A.length le_rfl).1.trans (Matrix.rank_le_width _)

theorem spans : space A n ≤ space (select A n) n := by
  simpa [select] using (first_spec A n A.length le_rfl).2

end TTOrder.RawBasis
