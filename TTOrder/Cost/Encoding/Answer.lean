module

public import TTOrder.Cost.Encoding.Order
public import TTOrder.Upper.Search.Global

/-! Global row bounds for arbitrary fields and for all input strings.
The bit count here measures the input length. A row is a reached
target of an interval, with no charge assigned to field operations. -/

@[expose] public section
namespace TTOrder

open Finset Search
variable {I K : Type} [Fintype I] [DecidableEq I] [Field K]
  {n : I → ℕ} {T : Tensor K n} {b : ℕ} {o : Option (List I)}

inductive Within (T : Tensor K n) (N : ℕ) : Option (List I) → Prop
  | zero (h : T = 0) : Within T N (some univ.toList)
  | combine (x : Coord n) (hx : T x ≠ 0) (a : Forest I)
      (m : (C : Finset I) → Memo ↥C)
      (h : ∀ C ∈ components T, Built (factorOn T x C) (m C) (a C))
      (hr : ∑ C ∈ components T, rows (factorOn T x C) (m C) (a C) ≤ rowBound N) :
      Within T N (assemble T x a)

theorem TableOutput.within [Infinite K] (h : TableOutput T o) {N : ℕ} (hd : Fintype.card I ≤ N) :
    Within T N o := by
  cases h with
  | zero h => exact .zero h
  | build x hx a ha =>
    obtain ⟨m,hm,hr⟩ := forest_rows x a ha
    exact .combine x hx a m hm (hr.trans (row_mono hd))

theorem search_tables [Nonempty I] (T : Tensor K n) (hb : 1 ≤ b) (h4 : b ≤ 4) :
    ∃ o, Within (fun x => extend K (pad T (4-b) x)) (Fintype.card I) o ∧
      OrderAnswer T b o ∧ ∀ w, o = some w →
        ∃ C : Train K n w 1, C.eval = T ∧ C.Bounded b := by
  let : Infinite (Extension K) := Infinite.of_injective
    (algebraMap (Polynomial K) (Extension K)) (IsFractionRing.injective _ _)
  obtain ⟨o,ho,ans⟩ := solve_small T hb h4
  exact ⟨o,ho.within le_rfl,ans⟩

namespace Encoding.Input

variable {c : Code K}

theorem on_bits (r : Reader c) (s : Bits) (hb : 1 ≤ b) (h4 : b ≤ 4) :
    (decode r s = none ∧ ¬∃ x, s = write c x) ∨
    ∃ X, decode r s = some X ∧ s = write c X ∧
      ∃ o, Within (fun x => extend K (pad X.eval (4-b) x)) s.length o ∧
        OrderAnswer X.eval b o ∧ ∀ w, o = some w →
          ∃ C : Train K X.n w 1, C.eval = X.eval ∧ C.Bounded b := by
  cases h : decode r s with
  | none => exact .inl ⟨rfl,(reject_iff r s).mp h⟩
  | some X =>
    let : Nonempty (Fin X.d) := ⟨⟨0,X.nonempty⟩⟩
    let : Infinite (Extension K) := Infinite.of_injective
      (algebraMap (Polynomial K) (Extension K)) (IsFractionRing.injective _ _)
    obtain ⟨o,ho,ans⟩ := solve_small X.eval hb h4
    exact .inr ⟨X,rfl,(decode_iff r).mp h,o,
      ho.within (by simpa using (read_bounds r h).1),ans⟩

end Encoding.Input
end TTOrder
