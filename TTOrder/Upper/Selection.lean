module

public import TTOrder.Upper.Selection.Dominance
public import TTOrder.Upper.Selection.Stable

/-! Choice of the deleted block and the type used in the repair.

`choose_star` uses only the lists of successful types and the uniform
family. For any subsequent walk, `usable` finds a type of an actual
specialized context along that walk. All the other specialized blocks
are whole at that cut, including the deleted one. -/

@[expose] public section
namespace TTOrder.Selection

open Product Module

variable {I K : Type} [DecidableEq I] [Fintype I] [Field K] [Infinite K] {n : I → ℕ}
  {T : Tensor K n} {L R S J star : Finset I} {F D : Finset (Finset I)} {w : List I}
  {p : Pivot T (outer T L R S) Sᶜ (cutRank T S)}
  {A : Subalgebra K (Matrix (Fin (cutRank T S)) (Fin (cutRank T S)) K)}

theorem usable (W : Window J w (D.erase star) (spanningSize (finrank K A)))
    (ht : T ≠ 0) (hw : Witness T L R S) (hf : UniformFamily p.V (family T L R S) F A)
    (ha : finrank K A ≤ 3) (hd : D ⊆ F) (hs : star ∈ D)
    (h : Walk (cutRank T) 4 J (S \ star) w)
    (hc : (if finrank K A = 2 then 1 else 3) ≤ W.candidates.card) :
    ∃ B ∈ W.candidates, ∃ t, B ∈ openBlocks (D.erase star) (cutAt J w t) ∧
      ∃ E ⊆ F, W.left ∪ W.right ⊆ E ∧ B ∈ E ∧ star ∈ E ∧
        (∀ X ∈ E, X ≠ B → X ⊆ cutAt J w t ∨ Disjoint X (cutAt J w t)) ∧
        ∃ τ, AtCut hf E (cutAt J w t) τ ∧ Viable hf B τ := by
  have hg := Finset.erase_subset star D
  have hlr := (Finset.union_subset W.left_subset W.right_subset).trans hg
  have whole (t) (ht : t ≤ w.length) : Disjoint star (cutAt J w t) :=
    Finset.disjoint_right.mpr fun _ hi => (Finset.mem_sdiff.mp ((h.inside ht).2 hi)).2
  by_cases htwo : finrank K A = 2
  · rw [ite_eq_left htwo] at hc
    obtain ⟨B,hb⟩ := Finset.card_pos.mp hc
    have hB := hg (W.mem_candidates.mp hb).1
    let E := insert B (insert star (W.left ∪ W.right))
    have he : E ⊆ F := (Finset.insert_subset hB (Finset.insert_subset hs hlr)).trans hd
    have hl : W.left ∪ W.right ⊆ E := by
      exact (Finset.subset_insert _ _).trans (Finset.subset_insert _ _)
    have hm : B ∈ E := Finset.mem_insert_self _ _
    have hn : star ∈ E := Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
    obtain ⟨t,ho,τ,hτ,hleg,hord⟩ :=
      two_candidate W hf ht hw htwo (hg.trans hd) he hl hm h hb
    obtain ⟨ha,hb'⟩ := W.interior hb ho
    refine ⟨B,hb,t,ho,E,he,hl,hm,hn,?_,τ,hτ,hleg,_,hord⟩
    intro X hx hne
    rcases Finset.mem_insert.mp ((Finset.mem_insert.mp hx).resolve_left hne) with rfl | hx
    · exact Or.inr (whole t (hb'.le.trans W.last))
    exact (Finset.mem_union.mp hx).imp (W.left_frozen ha.le X) (W.right_frozen hb'.le X)
  have hl := hf.lower
  have hthree : finrank K A = 3 := by omega
  rw [ite_eq_right htwo] at hc
  obtain ⟨B,hb,t,ho,τ,hτ,hleg,hord⟩ :=
    three_candidate W hf ht hw hthree hg hd h (by omega)
  have hB := hg (W.mem_candidates.mp hb).1
  obtain ⟨ha,hb'⟩ := W.interior hb ho
  refine ⟨B,hb,t,ho,D,hd,hlr,hB,hs,?_,τ,hτ,hleg,_,hord⟩
  intro X hx hne
  by_cases he : X = star
  · exact Or.inr (he.symm ▸ whole t (hb'.le.trans W.last))
  by_cases hm : X ⊆ cutAt J w t
  · exact Or.inl hm
  right
  by_contra hn
  have hop : X ∈ openBlocks (D.erase star) (cutAt J w t) :=
    mem_openBlocks.mpr ⟨Finset.mem_erase.mpr ⟨he,hx⟩,Window.touched_iff.mpr hn,hm⟩
  have hle := W.local_bound ht hw hf (hg.trans hd) h ha.le hb'.le
  rw [hthree] at hle
  exact hne (Finset.card_le_one.mp hle _ hop _ ho)

end TTOrder.Selection
