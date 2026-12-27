module

public import TTOrder.Clock.Decode
public import TTOrder.Clock.Encode
public import TTOrder.Cost.Padding

/-! The width-five equivalence and the shift of every threshold. These
are semantic statements. A representation of the input and its cost are
separate from the reduction of the cut conditions. -/

@[expose] public section
namespace TTOrder

variable {I : Instance}

theorem reduction_iff (K : Type) [Field K] (h : Valid3P I) :
    HasOrder (gadget K I) 5 ↔ ∃ b, Packing I b := by
  constructor
  · rintro ⟨w,hw⟩
    exact decode_good_order h hw
  · rintro ⟨b,hb⟩
    exact order_of_packing K h hb

/-- A witness over one field supplies a single order working over every field. -/
theorem uniform_order (K : Type) [Field K] (h : Valid3P I) :
    HasOrder (gadget K I) 5 ↔
      ∃ w, ∀ (F : Type) [Field F], Fits (gadget F I) 5 w := by
  constructor
  · intro hw
    obtain ⟨b,hb⟩ := (reduction_iff K h).mp hw
    exact ⟨Encode.order h hb, fun F _ => Encode.order_fits F h hb⟩
  · rintro ⟨w,hw⟩
    exact ⟨w,hw K⟩

theorem padded_reduction (K : Type) [Field K] (h : Valid3P I) (t : ℕ) :
    HasOrder (pad (gadget K I) t) (5+t) ↔ ∃ b, Packing I b :=
  (hasOrder_pad _ _ _).trans (reduction_iff K h)

theorem padded_lower (K : Type) [Field K] (h : Valid3P I) (t : ℕ) :
    ¬ HasOrder (pad (gadget K I) t) (4+t) :=
  fun hw => no_width_four K h ((hasOrder_pad _ _ _).mp hw)

/-- The fallback instance covers all malformed strings. -/
theorem unary_reduction (K : Type) [Field K] (s : List Bool) (b : ℕ) (hb : 5 ≤ b) :
    HasOrder (pad (gadget K (Unary.total s).val) (b-5)) b ↔
      ∃ I, Valid3P I ∧ Unary.encode I = s ∧ ∃ f, Packing I f := by
  have e := (padded_reduction K (Unary.total s).property (b-5)).trans (valid_packing s)
  rwa [Nat.add_sub_of_le hb] at e

end TTOrder
