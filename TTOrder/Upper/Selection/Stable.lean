module

public import TTOrder.Upper.Selection.Pass

/-! Recover one usable type at an actual opening of the induced order.
In dimension two the fallback to the regular summand needs no temporal
hypothesis. In dimension three we use a candidate of constant regularity. -/

@[expose] public section
namespace TTOrder.Selection

open Product Module Frozen

variable {I K : Type} [DecidableEq I] [Fintype I] [Field K] {n : I → ℕ}
  {T : Tensor K n} {L R S B Q P J Y : Finset I} {F E G : Finset (Finset I)}
  {w : List I} {t u : ℕ}
  {p : Pivot T (outer T L R S) Sᶜ (cutRank T S)}
  {A : Subalgebra K (Matrix (Fin (cutRank T S)) (Fin (cutRank T S)) K)}
  (W : Window J w G (spanningSize (finrank K A)))
  (hf : UniformFamily p.V (family T L R S) F A)

variable [Infinite K]

theorem two_candidate (ht : T ≠ 0) (hw : Witness T L R S) (ha : finrank K A = 2)
    (hg : G ⊆ F) (hd : E ⊆ F) (hlr : W.left ∪ W.right ⊆ E) (hB : B ∈ E)
    (h : Walk (cutRank T) 4 J Y w) (hb : B ∈ W.candidates) :
    ∃ t, B ∈ openBlocks G (cutAt J w t) ∧
      ∃ τ, AtCut hf E (cutAt J w t) τ ∧
        (letI : CommRing A := hf.commRing; Legal τ) ∧ Internal hf B τ (w.filter (· ∈ B)) := by
  classical
  let : CommRing A := hf.commRing
  have op := fun t (ho : B ∈ openBlocks G (cutAt J w t)) => opening W hf ht hw hg hd hlr hB h hb ho
  by_cases hr : ∃ t, B ∈ openBlocks G (cutAt J w t) ∧ AtCut hf E (cutAt J w t) .regular
  · obtain ⟨t,ho,he⟩ := hr
    refine ⟨t,ho,.regular,he,trivial,induced_order W hf (by omega) h hb trivial ?_⟩
    intro u hu
    obtain ⟨τ,hτ⟩ := op u hu
    cases τ with
    | regular => exact hτ.2.2
    | plus χ => exact le_trans (Nat.le_add_right _ _) hτ.2.2
    | dual =>
      have : finrank K A = 3 := hτ.1.1
      omega
  have chars (u) (hu : B ∈ openBlocks G (cutAt J w u)) :
      ∃ χ : A →ₐ[K] K, Passes hf E B (cutAt J w u) (.plus χ) := by
    obtain ⟨τ,hτ⟩ := op u hu
    cases τ with
    | regular => exact False.elim (hr ⟨u,hu,hτ.2.1⟩)
    | plus χ => exact ⟨χ,hτ⟩
    | dual =>
      have : finrank K A = 3 := hτ.1.1
      omega
  have ex : ∃ t, B ∈ openBlocks G (cutAt J w t) := by
    obtain ⟨t,_,_,ho⟩ := W.exists_open h hb
    exact ⟨t,ho⟩
  let t := Nat.find ex
  have ho : B ∈ openBlocks G (cutAt J w t) := Nat.find_spec ex
  obtain ⟨χ,hχ⟩ := chars t ho
  have fixed (u) (hu : B ∈ openBlocks G (cutAt J w u)) :
      Passes hf E B (cutAt J w u) (.plus χ) := by
    have le : t ≤ u := Nat.find_min' ex hu
    induction u, le using Nat.le_induction with
    | base => exact hχ
    | succ u htu ih =>
      have hp := Window.open_between htu (Nat.le_succ u) ho hu
      obtain ⟨ψ,hψ⟩ := chars _ hu
      have hlen := (W.interior hb hp).2.trans_le W.last
      have eq := adjacent hf hw ha hg hB hlen hp (ih hp) hψ
      exact eq.symm ▸ hψ
  exact ⟨t,ho,.plus χ,hχ.2.1,hχ.1,induced_order W hf (by omega) h hb hχ.1
    (fun u hu => (fixed _ hu).2.2)⟩

omit [Infinite K] in
theorem label_three (ha : finrank K A = 3) {τ : Kind K A} (hτ : Passes hf E B Q τ) :
    (τ = .regular ∧ Window.regular hf E Q) ∨
    (τ = .dual ∧ ¬Window.regular hf E Q) := by
  let : CommRing A := hf.commRing
  cases τ with
  | regular => exact .inl ⟨rfl,hτ.2.1⟩
  | plus χ =>
    have : finrank K A = 2 := hτ.1
    omega
  | dual =>
    obtain ⟨χ,hχ⟩ := hτ.1.2
    refine .inr ⟨rfl,fun h => ?_⟩
    let f := Window.context p A E Q
    have he := regular_not_dual (K := K) (A := A) (M := space f) (action f) hχ
    exact he h hτ.2.1

theorem three_candidate (ht : T ≠ 0) (hw : Witness T L R S) (ha : finrank K A = 3)
    (hg : G ⊆ E) (hd : E ⊆ F) (h : Walk (cutRank T) 4 J Y w) (hc : 2 ≤ W.candidates.card) :
    ∃ B ∈ W.candidates, ∃ t, B ∈ openBlocks G (cutAt J w t) ∧
      ∃ τ, AtCut hf E (cutAt J w t) τ ∧
        (letI : CommRing A := hf.commRing; Legal τ) ∧ Internal hf B τ (w.filter (· ∈ B)) := by
  obtain ⟨B,hb,t,ho,hfix⟩ := W.three_candidate ht hw hf ha hg hd h hc
  have hlr := (Finset.union_subset W.left_subset W.right_subset).trans hg
  have hB := hg (W.mem_candidates.mp hb).1
  have op := fun u (hu : B ∈ openBlocks G (cutAt J w u)) =>
    opening W hf ht hw (hg.trans hd) hd hlr hB h hb hu
  obtain ⟨τ,hτ⟩ := op _ ho
  refine ⟨B,hb,t,ho,τ,hτ.2.1,hτ.1,induced_order W hf ha.le h hb hτ.1 ?_⟩
  intro u hu
  obtain ⟨σ,hσ⟩ := op u hu
  have eq : σ = τ := by
    have hh := hfix u hu
    rcases label_three hf ha hτ with ⟨rfl,h₁⟩ | ⟨rfl,h₁⟩ <;>
      rcases label_three hf ha hσ with ⟨rfl,h₂⟩ | ⟨rfl,h₂⟩
    · rfl
    · exact False.elim (h₂ (hh.mpr h₁))
    · exact False.elim (h₁ (hh.mp h₂))
    · rfl
  exact eq ▸ hσ.2.2

end TTOrder.Selection
