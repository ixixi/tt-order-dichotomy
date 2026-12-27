module

public import TTOrder.Clock.Input
public import TTOrder.Clock.Equivalence
public import TTOrder.Cost.PadTrain

/-! The actual train realizes the gap, uniformly in the coefficient field.
No packing appears in the definition of the train. -/

@[expose] public section
namespace TTOrder

variable {I : Instance} (K : Type) [Field K]

/-- Having optimum b means that b works and every smaller width fails. -/
def Optimum {J : Type} [Fintype J] [DecidableEq J] {n : J → ℕ}
    {F : Type} [Field F] (T : Tensor F n) (b : ℕ) : Prop :=
  HasOrder T b ∧ ∀ a < b, ¬ HasOrder T a

theorem gap_five_six (h : Valid3P I) :
    Input.Deterministic (inputTT K h) ∧ (inputTT K h).Bounded 6 ∧
    (∀ x, (inputTT K h).eval x = 0 ∨ (inputTT K h).eval x = 1) ∧
    Fits (inputTT K h).eval 6 (inputOrder I) ∧
    14 < (inputOrder I).length ∧
    cutRank (inputTT K h).eval ((inputOrder I).take 14).toFinset = 6 ∧
    (inputTT K h).bond 14 = 6 ∧
    (Optimum (inputTT K h).eval 5 ↔ ∃ b, Packing I b) ∧
    (Optimum (inputTT K h).eval 6 ↔ ¬ ∃ b, Packing I b) := by
  rw [eval_inputTT]
  obtain ⟨ht,hr⟩ := inputOrder_fourteen K h
  refine ⟨inputTT_deterministic K h, inputTT_bounded K h, gadget_binary K I,
    inputOrder_fits K h, ht, hr, inputTT_bond_fourteen K h, ?_, ?_⟩
  · exact ⟨fun hp => (reduction_iff K h).mp hp.1,fun hpack =>
      ⟨(reduction_iff K h).mpr hpack,fun _ ha hw =>
        no_width_four K h (hasOrder_mono hw (by omega))⟩⟩
  · exact ⟨fun hp hpack => hp.2 5 (by decide) ((reduction_iff K h).mpr hpack),
      fun hpack => ⟨⟨_,inputOrder_fits K h⟩,fun _ ha hw =>
        hpack ((reduction_iff K h).mp (hasOrder_mono hw (by omega)))⟩⟩

theorem inputTT_pad_eval (h : Valid3P I) (t : ℕ) :
    ((inputTT K h).pad t).eval = pad (gadget K I) t := by
  obtain ⟨ht,_⟩ := inputOrder_fourteen K h
  have hne : inputOrder I ≠ [] := by intro e; simp [e] at ht
  rw [Train.eval_pad _ _ hne (inputOrder_fits K h).2.1,eval_inputTT]

theorem inputTT_pad_gap (h : Valid3P I) (t : ℕ) :
    ((inputTT K h).pad t).Bounded (6+t) ∧ ((inputTT K h).pad t).bond 14 = 6+t ∧
    Fits ((inputTT K h).pad t).eval (6+t) (inputOrder I) ∧
    cutRank ((inputTT K h).pad t).eval ((inputOrder I).take 14).toFinset = 6+t ∧
    (Optimum ((inputTT K h).pad t).eval (5+t) ↔ ∃ b, Packing I b) ∧
    (Optimum ((inputTT K h).pad t).eval (6+t) ↔ ¬ ∃ b, Packing I b) := by
  obtain ⟨ht,hr⟩ := inputOrder_fourteen K h
  have hf := (fits_pad _ t _ _).mpr (inputOrder_fits K h)
  rw [inputTT_pad_eval,Train.bond_pad_internal _ _ (by decide) ht,inputTT_bond_fourteen,
    rank_pad_prefix _ _ (inputOrder_fits K h).1 (by decide) ht,hr]
  refine ⟨Train.bounded_pad _ (inputTT_bounded K h) t,rfl,hf,rfl,?_,?_⟩
  · exact ⟨fun hp => (padded_reduction K h t).mp hp.1,fun hpack =>
      ⟨(padded_reduction K h t).mpr hpack,fun _ ha hw =>
        padded_lower K h t (hasOrder_mono hw (by omega))⟩⟩
  · exact ⟨fun hp hpack => hp.2 (5+t) (by omega) ((padded_reduction K h t).mpr hpack),
      fun hpack => ⟨⟨_,hf⟩,fun _ ha hw =>
        hpack ((padded_reduction K h t).mp (hasOrder_mono hw (by omega)))⟩⟩

theorem unary_train_reduction (s : List Bool) (b : ℕ) (hb : 5 ≤ b) :
    HasOrder ((inputTT K (Unary.total s).property).pad (b-5)).eval b ↔
      ∃ I, Valid3P I ∧ Unary.encode I = s ∧ ∃ f, Packing I f := by
  rw [inputTT_pad_eval]
  exact unary_reduction K s b hb

end TTOrder
