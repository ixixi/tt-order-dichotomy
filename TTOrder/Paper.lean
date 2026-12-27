module

public import TTOrder.Cost.Encoding.Answer
public import TTOrder.Clock.Uniform

/-! Main statements. The table count includes all components, and
every allowed table makes the correct decision. For the uniform gap
the optimal permutation is quantified before the coefficient field. -/

@[expose] public section
namespace TTOrder

open Finset Search
variable {I K : Type} [Fintype I] [DecidableEq I] [Field K]
  {n : I → ℕ} {T : Tensor K n} {N b : ℕ} {o : Option (List I)}

theorem Within.tableOutput [Infinite K] (h : Within T N o) : TableOutput T o := by
  cases h with
  | zero ht => exact .zero ht
  | combine x hx a m hm _ =>
    refine .build x hx a (fun C hc => ⟨m C,hm C hc,?_⟩)
    exact (hm C hc).totals (factorOn_ne_zero hx C) (factorOn_single hx hc)

theorem zero_order {F : Type} [Field F] (φ : K →+* F)
    (h : (fun x => φ (pad T (4-b) x)) = 0) (h₄ : b ≤ 4) {w : List I}
    (hn : w.Nodup) (ha : w.toFinset = univ) : Fits T b w := by
  rw [← fits_pad T (4-b),← fits_map φ,h,Nat.add_sub_of_le h₄]
  exact ⟨hn,ha,fun _ _ _ => (cutRank_zero _).trans_le (Nat.zero_le _)⟩

theorem Within.answer {F : Type} [Field F] [Infinite F] {φ : K →+* F}
    (h : Within (fun x => φ (pad T (4-b) x)) N o) (h₄ : b ≤ 4) :
    OrderAnswer T b o := by
  have hc := h.tableOutput.correct
  have he := Nat.add_sub_of_le h₄
  refine ⟨fun w hw => ?_,hc.2.trans (not_congr ?_)⟩
  · apply (fits_pad T (4-b) b w).mp
    rw [he]
    exact (fits_map φ _ _ _).mp (hc.1 w hw)
  · rw [hasOrder_map]
    simpa only [he] using hasOrder_pad T (4-b) b

/-- Search tables through width four. A correct outcome is independent of choices of tables
and stored paths. The order itself may depend on these choices. -/
theorem search_through_four [Nonempty I] (T : Tensor K n) (hb : 1 ≤ b) (h₄ : b ≤ 4) :
    let U := fun x => extend K (pad T (4-b) x)
    (∃ o, Within U (Fintype.card I) o) ∧
      ∀ N o, Within U N o →
        (o = none ↔ ¬ HasOrder T b) ∧
        ∀ w, o = some w → Fits T b w ∧
          ∃ C : Train K n w 1, C.eval = T ∧ C.Bounded b := by
  let : Infinite (Extension K) := Infinite.of_injective
    (algebraMap (Polynomial K) (Extension K)) (IsFractionRing.injective _ _)
  obtain ⟨o,ho,_⟩ := search_tables T hb h₄
  refine ⟨⟨o,ho⟩,fun _ _ h => ?_⟩
  have ha := Within.answer (φ := extend K) (T := T) h h₄
  refine ⟨ha.2,fun w hw => ?_⟩
  have hf := ha.1 w hw
  have hn : w ≠ [] := by
    rintro rfl
    obtain ⟨i⟩ := ‹Nonempty I›
    have hm : i ∈ ([] : List I).toFinset := hf.2.1.symm ▸ mem_univ i
    simp at hm
  exact ⟨hf,((verify_reconstruct T hb hn).mp hf).2.2⟩

open scoped Classical in
/-- The rank gap in the "Saving one state" reduction at b = 5+t.
The input cores are specified independently of any witness for the packing.
The machine package proves the result on encoded inputs in
`TTOrder.saving_one_state` and the classification in `TTOrder.fixed_width_dichotomy`. -/
theorem uniform_rank_gap {P : Instance} (h : Valid3P P) (t : ℕ) :
    ∃ w : List (Axis P), ∀ (F : Type) [Field F],
      let C := (inputTT F h).pad t
      let a := if ∃ f, Packing P f then 5+t else 6+t
      C.Deterministic ∧ (∀ x, C.eval x = 0 ∨ C.eval x = 1) ∧
      C.Bounded (6+t) ∧ 14 < (inputOrder P).length ∧ C.bond 14 = 6+t ∧
      Fits C.eval (6+t) (inputOrder P) ∧
      cutRank C.eval ((inputOrder P).take 14).toFinset = 6+t ∧
      Fits C.eval a w ∧ Optimum C.eval a := by
  obtain ⟨w,hw⟩ := uniform_gap h t
  refine ⟨w,fun F _ => ?_⟩
  obtain ⟨hd,he⟩ := deterministic_input F h t
  obtain ⟨hb,hr,ho,hc,_⟩ := inputTT_pad_gap F h t
  exact ⟨hd,he,hb,(inputOrder_fourteen F h).1,hr,ho,hc,hw F⟩

end TTOrder
