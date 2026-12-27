module

public import TTOrder.Upper.Repair.Trials

/-! The usable type need only certify existence. The trial list searches
all stored types, so the procedure need not identify the type of a cut. -/

@[expose] public section
namespace TTOrder.Repair

open Module Finset Product Selection

variable {I K : Type} [Fintype I] [DecidableEq I] [Field K] [Infinite K]
  {n : I → ℕ} {T : Tensor K n} {J L R S Z B : Finset I} {w : List I} {t : ℕ}
  {F D E : Finset (Finset I)}
  {p : Pivot T (outer T L R S) Sᶜ (cutRank T S)}
  {A : Subalgebra K (Matrix (Fin (cutRank T S)) (Fin (cutRank T S)) K)}
  {Y : Finset (Kind K A)} {τ : Kind K A} {orders : Finset I → Kind K A → List I}

theorem success (ht : T ≠ 0) (hw : Witness T L R S) (hj : J ⊆ L)
    (hf : UniformFamily p.V (family T L R S) F A)
    (hy : Covers hf Y) (hs : Stored hf orders)
    (hz : Z ∈ F) (hm : ∀ X ∈ D, ∀ σ, Viable hf X σ → Viable hf Z σ)
    (h : Walk (cutRank T) 4 J (S \ Z) w)
    (W : Window J w (D.erase Z) (spanningSize (finrank K A)))
    (hb : B ∈ W.candidates) (ho : B ∈ openBlocks (D.erase Z) (cutAt J w t))
    (he : E ⊆ F) (he' : W.left ∪ W.right ⊆ E) (hbe : B ∈ E) (hze : Z ∈ E)
    (whole : ∀ X ∈ E, X ≠ B → X ⊆ cutAt J w t ∨ Disjoint X (cutAt J w t))
    (ha : AtCut hf E (cutAt J w t) τ) (hi : Viable hf B τ) :
    ∃ u ∈ trials hf hy orders Z w, Walk (cutRank T) 4 J S u := by
  obtain ⟨hne,hbd⟩ := mem_erase.mp (W.mem_candidates.mp hb).1
  obtain ⟨h₁,h₂⟩ := W.interior hb ho
  have ht' := h₂.le.trans W.last
  have hz' : Z ∉ W.left ∪ W.right := fun hmem =>
    notMem_erase _ _ (union_subset W.left_subset W.right_subset hmem)
  have gap : Gap E W.left W.right B (cutAt J w t) := {
    pairwise := fun _ hx _ hy hn => blocks_disjoint (hf.subset (he hx)) (hf.subset (he hy)) hn
    left := subset_union_left.trans he'
    right := subset_union_right.trans he'
    before := W.left_frozen h₁.le
    after := W.right_frozen h₂.le
    active := hbe
    free := W.outside_groups hb
    whole := whole }
  exact ⟨_,mem_trials hf hy orders Z w (he hbe) hi ht',
    restore_order ht hw hj hf he W.left_card W.right_card hze hz' h ht' gap hne ha
      (hs B (he hbe) τ hi) (hs Z hz τ (hm B hbd τ hi))⟩

end TTOrder.Repair
