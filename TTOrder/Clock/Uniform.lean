module

public import TTOrder.Clock.Gap
public import TTOrder.Cost.Deterministic

/-! The padded input still has a deterministic zero-one transition
in every physical slice. A packing supplies one order over all fields. -/

@[expose] public section
namespace TTOrder

variable {I : Instance} {K : Type} [Field K]

theorem Input.Deterministic.general {w : List (Axis I)} {p : ℕ}
    {C : Input.BinaryTrain K w p} (h : Input.Deterministic C) : C.Deterministic := by
  induction C with
  | nil => trivial
  | cons G C ih => exact ⟨fun x r => ⟨h.1 x r,h.2.1 x r⟩,ih h.2.2⟩

theorem deterministic_input (K : Type) [Field K] (h : Valid3P I) (t : ℕ) :
    ((inputTT K h).pad t).Deterministic ∧
    (∀ x, ((inputTT K h).pad t).eval x = 0 ∨ ((inputTT K h).pad t).eval x = 1) := by
  have hd := (inputTT_deterministic K h).general.pad t
  exact ⟨hd,fun x => hd.run_binary x 0⟩

theorem packing_order_uniform (h : Valid3P I) {f : Item I → Bin I} (hp : Packing I f)
    (t : ℕ) (K : Type) [Field K] :
    Fits ((inputTT K h).pad t).eval (5+t) (Encode.order h hp) := by
  rw [inputTT_pad_eval,fits_pad]
  exact Encode.order_fits K h hp

open scoped Classical in
theorem uniform_gap (h : Valid3P I) (t : ℕ) :
    ∃ w : List (Axis I), ∀ (K : Type) [Field K],
      let T := ((inputTT K h).pad t).eval
      let b := if ∃ f, Packing I f then 5+t else 6+t
      Fits T b w ∧ Optimum T b := by
  classical
  by_cases he : ∃ f, Packing I f
  · obtain ⟨f,hf⟩ := he
    refine ⟨Encode.order h hf,fun K _ => ?_⟩
    dsimp only
    rw [ite_eq_left (show ∃ f, Packing I f from ⟨_,hf⟩)]
    exact ⟨packing_order_uniform h hf t K,(inputTT_pad_gap K h t).2.2.2.2.1.mpr ⟨_,hf⟩⟩
  · refine ⟨inputOrder I,fun K _ => ?_⟩
    dsimp only
    rw [ite_eq_right he]
    have hg := inputTT_pad_gap K h t
    exact ⟨hg.2.2.1,hg.2.2.2.2.2.mpr he⟩

end TTOrder
