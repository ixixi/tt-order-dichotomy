module

public import TTOrder.Cost.Prepare.Uniform

/-! The number of successful pivots in the list scan is the
dimension of the input span. This turns the same elimination into a
dimension test and a containment test. -/

@[expose] public section
namespace TTOrder.Prepare
open Module Submodule Elimination

variable {K X L : Type} [Field K]

def residual (W : List (Work K X L)) := span K {v | ∃ x ∈ W, v = x.1}

theorem mem_residual {W : List (Work K X L)} {x} (hx : x ∈ W) :
    x.1 ∈ residual W := subset_span ⟨x,hx,rfl⟩

theorem zero_column {W : List (Work K X L)} {i : X} (h : ∀ u ∈ W, u.1 i = 0)
    {v : X → K} (hv : v ∈ residual W) : v i = 0 := by
  have hk : residual W ≤ LinearMap.ker (LinearMap.proj i) := by
    rw [residual,span_le]
    rintro _ ⟨u,hu,rfl⟩
    exact LinearMap.mem_ker.mpr (h _ hu)
  exact LinearMap.mem_ker.mp (hk hv)

variable [Fintype X]

theorem clear_rank (W : List (Work K X L)) (i : X) {u : Work K X L} (hu : u ∈ W)
    (hi : u.1 i ≠ 0) :
    finrank K (residual (W.map (clear i u))) + 1 = finrank K (residual W) := by
  let U := residual (W.map (clear i u))
  have h : U ≤ residual W := by
    unfold U; rw [residual,span_le]
    rintro _ ⟨v,hv,rfl⟩
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hv
    exact sub_mem (mem_residual hx) (smul_mem _ _ (mem_residual hu))
  have hn : u.1 ∉ U := by
    intro hx
    apply hi
    refine zero_column ?_ hx
    intro v hv
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hv
    exact clear_zero hi _
  have hl : finrank K U < finrank K (residual W) :=
    finrank_lt_finrank_of_lt (lt_of_le_not_ge h fun e => hn (e (mem_residual hu)))
  have hs : residual W ≤ U ⊔ K ∙ u.1 := by
    rw [residual,span_le]
    rintro _ ⟨v,hv,rfl⟩
    have hx : v.1 - (v.1 i / u.1 i) • u.1 ∈ U :=
      mem_residual (List.mem_map.mpr ⟨v,hv,rfl⟩ : clear i u v ∈ W.map (clear i u))
    exact Submodule.mem_sup.mpr ⟨_,hx,_,smul_mem _ _ (mem_span_singleton_self u.1),
      sub_add_cancel _ _⟩
  have he := finrank_sup_add_finrank_inf_eq U (K ∙ u.1)
  rw [finrank_span_singleton (show u.1 ≠ 0 from fun he => hi (he ▸ rfl))] at he
  have ht := finrank_mono hs
  change finrank K U + 1 = _
  omega

variable [DecidableEq K]

theorem scan_rank (cols : List X) (W : List (Work K X L))
    (h : ∀ i, i ∈ cols ∨ ∀ v ∈ W, v.1 i = 0) :
    (scan cols W).1.length = finrank K (residual W) := by
  induction cols generalizing W with
  | nil =>
    have he : residual W = ⊥ := by
      apply eq_bot_iff.mpr
      intro v hv
      change v = 0
      exact funext fun i => zero_column ((h i).resolve_left List.not_mem_nil) hv
    rw [he]
    simp [scan]
  | cons i is ih =>
    rw [scan]
    split
    next h0 =>
      refine ih _ ?_
      intro j
      by_cases hj : j = i
      · subst j; exact Or.inr (choose_none h0)
      simpa only [List.mem_cons,hj,false_or] using h j
    next u h1 =>
      obtain ⟨hu,hi⟩ := choose_some h1
      dsimp only
      rw [List.length_cons,← clear_rank W i hu hi]
      congr 1
      apply ih
      intro j
      by_cases hj : j ∈ is
      · exact .inl hj
      refine Or.inr ?_
      intro v hv
      obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hv
      by_cases he : j = i
      · subst j; exact clear_zero hi _
      have hz := (h j).resolve_left (fun e => hj ((List.mem_cons.mp e).resolve_left he))
      simp [clear,hz u hu,hz x hx]

theorem select_rank (cols : List X) (B : List (Record K X L))
    (hc : ∀ i, i ∈ cols) :
    (select cols B).1.length = finrank K (span K {v | ∃ x ∈ B, v = x.1}) := by
  rw [select,scan_rank _ _ (fun i => Or.inl (hc i)),residual]
  have he : {v | ∃ x ∈ B.map start, v = x.1} = {v | ∃ x ∈ B, v = x.1} := by
    ext x
    simp [start]
  rw [he]

end TTOrder.Prepare
