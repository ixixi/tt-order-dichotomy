module

public import TTOrderMachine.GateTime
public import TTOrderMachine.Low
public import TTOrderMachine.FlatFactor.Spec

/-! The only remaining case of the connected search is a row with
at least 177 pieces. Its implementation may depend on the field. -/

@[expose] public section
namespace TTOrder.Queue
open Encoding Cslib.Encoding Turing.MultiTapeTM ComputableInPolyTime

variable {K F : Type} [Field K] [Field F] [DecidableEq K] [Infinite F]
  {c : Code K} {r : Reader c} {φ : K →+* F} {e : K ↪ Encoding.Bits}

theorem connected (t : RawBasis.Test r 4 e) (p : Partial.Probe r φ)
    (a : Encoding.Bits → Heavy) (ha : HeavyTime encBits a)
    (hh : ∀ {s : Encoding.Bits} {u : Input K}, Input.decode r s = some u →
      let T := fun x => φ (u.eval x)
      T ≠ 0 → (∀ i j, SameComponent T i j) → Resolves (Low.view u.d) T (a s)) :
    Grouping.ConnectedSearch r φ 4 := by
  have hf := Low.fast t p
  refine ⟨_,(ha.row hf).output hf length_bits,?_⟩
  intro s u hu T ht hc ho
  have hN := (Input.read_bounds r hu).1
  have hr := Low.ask_ok p hu
  have he := ((hh hu ht hc).local_row hr).compile ht hc hr
    (by simpa using hN : Fintype.card (Fin u.d) ≤ s.length)
    (fun i => i.isLt.trans_le hN) trim_eq
  obtain ⟨w,hw,h⟩ := he.order ho
  refine ⟨w,hw,?_⟩
  dsimp only [compile]
  rw [Low.ground_eq t hu,h]
  rfl

end TTOrder.Queue
