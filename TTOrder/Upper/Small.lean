module

public import TTOrder.Upper.Search.Total
public import TTOrder.Cost.Padding
public import TTOrder.TT
public import Mathlib.RingTheory.Localization.FractionRing

/-! From one schedule per nonzero component to every small threshold.
Padding is undone before reconstruction, including over finite fields. -/

@[expose] public section
namespace TTOrder

open Finset Search
variable {I K F : Type} [Fintype I] [DecidableEq I] [Field K] [Field F]
  {n : I → ℕ} {T : Tensor K n} {b : ℕ} {o : Option (List I)}

/-- The zero case and the table data available on a nonzero input. -/
inductive TableOutput (T : Tensor K n) : Option (List I) → Prop
  | zero (h : T = 0) : TableOutput T (some univ.toList)
  | build (x : Coord n) (hx : T x ≠ 0) (a : Forest I)
      (ha : ∀ C ∈ components T, Certified (factorOn T x C) (a C)) :
      TableOutput T (assemble T x a)

theorem table_exists [Infinite K] (T : Tensor K n) : ∃ o, TableOutput T o := by
  by_cases h : T = 0
  · exact ⟨_,.zero h⟩
  obtain ⟨x,hx⟩ := Function.ne_iff.mp h
  classical
  have hc (C : Finset I) : ∃ a, C ∈ components T → Certified (factorOn T x C) a := by
    by_cases he : C ∈ components T
    · obtain ⟨a,ha⟩ := certified_exists (factorOn_ne_zero hx C) (factorOn_single hx he)
      exact ⟨a,fun _ => ha⟩
    exact ⟨fun _ => stop _,fun h => (he h).elim⟩
  choose a ha using hc
  exact ⟨_,.build x hx a ha⟩

theorem TableOutput.correct [Infinite K] (h : TableOutput T o) : OrderAnswer T 4 o := by
  cases h with
  | build x hx a ha =>
    apply assemble_correct hx
    intro C hc
    obtain ⟨_,h,_⟩ := ha C hc
    exact (h.sound (factorOn_ne_zero hx C) (factorOn_single hx hc)).1
  | zero h =>
    subst T
    have hf : Fits (0 : Tensor K n) 4 univ.toList :=
      ⟨nodup_toList _,toList_toFinset _,fun _ _ _ => (cutRank_zero _).trans_le (Nat.zero_le _)⟩
    exact ⟨fun _ e => (Option.some.inj e) ▸ hf,iff_of_false (by simp) fun hn => hn ⟨_,hf⟩⟩

theorem solve_small_over [Infinite F] (φ : K →+* F) (T : Tensor K n) (hb : b ≤ 4) :
    ∃ o, TableOutput (fun x => φ (pad T (4-b) x)) o ∧ OrderAnswer T b o := by
  obtain ⟨o,h⟩ := table_exists (fun x => φ (pad T (4-b) x))
  have he : b + (4-b) = 4 := Nat.add_sub_of_le hb
  refine ⟨o,h,fun w hw => ?_,h.correct.2.trans (not_congr ?_)⟩
  · apply (fits_pad T (4-b) b w).mp
    rw [he]
    exact (fits_map φ _ _ _).mp (h.correct.1 w hw)
  · rw [hasOrder_map]
    simpa only [he] using hasOrder_pad T (4-b) b

abbrev Extension (K : Type) [Field K] := FractionRing (Polynomial K)

noncomputable def extend (K : Type) [Field K] : K →+* Extension K :=
  (algebraMap (Polynomial K) (Extension K)).comp Polynomial.C

theorem solve_small [Nonempty I] (T : Tensor K n) (hb : 1 ≤ b) (h4 : b ≤ 4) :
    ∃ o, TableOutput (fun x => extend K (pad T (4-b) x)) o ∧
      OrderAnswer T b o ∧ ∀ w, o = some w →
        ∃ C : Train K n w 1, C.eval = T ∧ C.Bounded b := by
  let : Infinite (Extension K) := Infinite.of_injective
    (algebraMap (Polynomial K) (Extension K)) (IsFractionRing.injective _ _)
  obtain ⟨o,h,ha⟩ := solve_small_over (extend K) T h4
  refine ⟨o,h,ha,fun w hw => ?_⟩
  have hf := ha.1 w hw
  have hn : w ≠ [] := by
    rintro rfl
    have := hf.2.1
    obtain ⟨i⟩ := ‹Nonempty I›
    have h : i ∈ ([] : List I).toFinset := this.symm ▸ mem_univ i
    simp at h
  exact ((verify_reconstruct T hb hn).mp hf).2.2

end TTOrder
