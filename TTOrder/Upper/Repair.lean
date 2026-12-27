module

public import TTOrder.Upper.Repair.Success
public import TTOrder.Upper.Selection
public import TTOrder.Upper.Repair.Length

/-! Choose a block before the shorter walk is known. Each shorter
walk is repairable using any stored successful orders. -/

@[expose] public section
namespace TTOrder

open Finset Module Product Selection Repair

variable {I K : Type} [Fintype I] [DecidableEq I] [Field K] [Infinite K]
  {n : I → ℕ} {T : Tensor K n} {J L R S : Finset I}
  {F : Finset (Finset I)}
  {p : Pivot T (outer T L R S) Sᶜ (cutRank T S)}
  {A : Subalgebra K (Matrix (Fin (cutRank T S)) (Fin (cutRank T S)) K)}

theorem repair_at (ht : T ≠ 0) (hw : Witness T L R S) (hj : J ⊆ L)
    (hn : Window.NoSingle T J S)
    (hf : UniformFamily p.V (family T L R S) F A) (ha : finrank K A ≤ 3)
    {Z : Finset I} (hz : Z ∈ F) {D : Finset (Finset I)} (hd : D ⊆ F) (hz' : Z ∈ D)
    (hc : (if finrank K A = 2 then 8 else 36) ≤ D.card)
    (hm : ∀ B ∈ D, ∀ τ, Viable hf B τ → Viable hf Z τ) :
    J ⊆ S \ Z ∧ S \ Z ⊂ S ∧
      (Reach (cutRank T) 4 J S ↔ Reach (cutRank T) 4 J (S \ Z)) ∧
      ∀ Y, ∀ hy : Covers hf Y, ∀ orders, Stored hf orders → ∀ w,
        Walk (cutRank T) 4 J (S \ Z) w →
        (trials hf hy orders Z w).card ≤ 72 * (w.length + 1) ∧
        ∃ u ∈ trials hf hy orders Z w, Walk (cutRank T) 4 J S u := by
  have hsize : ∀ B ∈ F, 2 ≤ B.card :=
    fun B hb => Window.block_size hw hj hn B (hf.subset hb)
  have back (Y) (hy : Covers hf Y) (orders) (hs : Stored hf orders)
      (w) (h : Walk (cutRank T) 4 J (S \ Z) w) :
      ∃ u ∈ trials hf hy orders Z w, Walk (cutRank T) 4 J S u := by
    obtain ⟨W,hc',_⟩ := Window.after_deletion ht hw hj hsize hf hd hz' ha hc h
    obtain ⟨B,hb,t,ho,E,he,he',hbe,hze,whole,τ,hτ,hi⟩ :=
      usable W ht hw hf ha hd hz' h hc'
    exact success ht hw hj hf hy hs hz hm h W hb ho he he' hbe hze whole hτ hi
  have hZ := hf.subset hz
  refine ⟨hj.trans (Window.erase_rank hw hZ).1,⟨sdiff_subset,?_⟩,?_,?_⟩
  · obtain ⟨i,hi⟩ := block_nonempty hZ
    intro hs
    exact (mem_sdiff.mp (hs (block_subset hw.follows hZ hi))).2 hi
  · constructor
    · rintro ⟨w,h⟩
      exact ⟨_,Window.project_block hw hj hZ h⟩
    · rintro ⟨w,h⟩
      obtain ⟨Y,hy⟩ := cover_types hf ha
      obtain ⟨orders,hs⟩ := stored_exists hf
      obtain ⟨u,_,hu⟩ := back Y hy orders hs w h
      exact ⟨u,hu⟩
  · exact fun Y hy orders hs w h =>
      ⟨trials_bound hf hy orders Z w,back Y hy orders hs w h⟩

/-- The deletion choice depends on the viable-type lists, without
inspecting a walk or making any choice of the stored orders. -/
theorem delete_repair (ht : T ≠ 0) (hw : Witness T L R S) (hj : J ⊆ L)
    (hn : Window.NoSingle T J S)
    (hf : UniformFamily p.V (family T L R S) F A) (ha : finrank K A ≤ 3) :
    ∃ Z ∈ F, J ⊆ S \ Z ∧ S \ Z ⊂ S ∧
      (Reach (cutRank T) 4 J S ↔ Reach (cutRank T) 4 J (S \ Z)) ∧
      ∀ Y, ∀ hy : Covers hf Y, ∀ orders, Stored hf orders → ∀ w,
        Walk (cutRank T) 4 J (S \ Z) w →
        (trials hf hy orders Z w).card ≤ 72 * (w.length + 1) ∧
        ∃ u ∈ trials hf hy orders Z w, Walk (cutRank T) 4 J S u := by
  obtain ⟨Z,hz,D,hd,hz',hc,hm⟩ := choose_star hf ha
  exact ⟨Z,hz,repair_at ht hw hj hn hf ha hz hd hz' hc hm⟩

/-- One alternative for every large family in a component. The rank
witness suffices to produce the pivot and the selected subalgebra. -/
theorem large_family_step (ht : T ≠ 0) (hw : Witness T L R S) (hj : J ⊆ L)
    (hn : Window.NoSingle T J S) (single : ∀ i j, SameComponent T i j)
    (many : 177 ≤ (family T L R S).card) :
    ∃ (p : Pivot T (outer T L R S) Sᶜ (cutRank T S)), ∃ F A,
      UniformFamily p.V (family T L R S) F A ∧
      ((4 ≤ finrank K A ∧ ¬Reach (cutRank T) 4 J S) ∨
       (finrank K A ≤ 3 ∧ ∃ Z ∈ F, J ⊆ S \ Z ∧ S \ Z ⊂ S ∧
         (Reach (cutRank T) 4 J S ↔ Reach (cutRank T) 4 J (S \ Z)) ∧
         ∃ f : List I → Finset (List I), ∀ w, Walk (cutRank T) 4 J (S \ Z) w →
           (f w).card ≤ 72 * (w.length + 1) ∧
           (∀ u ∈ f w, u.length ≤ 3 * Fintype.card I) ∧
           ∃ u ∈ f w, Walk (cutRank T) 4 J S u)) := by
  obtain ⟨p⟩ := hw.pivot
  obtain ⟨F,A,hf⟩ := product_extract hw single many p
  refine ⟨p,F,A,hf,?_⟩
  by_cases ha : 4 ≤ finrank K A
  · exact .inl ⟨ha,Window.reject ht hw hj
      (fun B hb => Window.block_size hw hj hn B (hf.subset hb)) hf ha⟩
  have hu : finrank K A ≤ 3 := by omega
  obtain ⟨Z,hz,hl,hs,he,hr⟩ := delete_repair ht hw hj hn hf hu
  obtain ⟨Y,hy⟩ := cover_types hf hu
  obtain ⟨orders,ho⟩ := short_exists hf
  refine .inr ⟨hu,Z,hz,hl,hs,he,trials hf hy orders Z,?_⟩
  intro w hw'
  obtain ⟨hc,hs'⟩ := hr Y hy orders ho.1 w hw'
  exact ⟨hc,fun _ hv => trials_length hf hy ho hz hw'.length_bound hv,hs'⟩

end TTOrder
