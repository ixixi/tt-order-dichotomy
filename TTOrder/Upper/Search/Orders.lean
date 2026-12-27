module

public import TTOrder.Upper.Search.Memo
public import TTOrder.Upper.Auxiliary

/-! Obtain the trial lists from two sources. Only the regular action
in dimension two reads an interval, always of smaller interior size.
All other entries use one high-rank search or its reverse. -/

@[expose] public section
namespace TTOrder.Search

open Finset Selection Product Module Repair
variable {I K : Type} [Fintype I] [DecidableEq I] [Field K]
  {n : I → ℕ} {T : Tensor K n} {J L R S B : Finset I}
  {F : Finset (Finset I)}
  {p : Pivot T (outer T L R S) Sᶜ (cutRank T S)}
  {A : Subalgebra K (Matrix (Fin (cutRank T S)) (Fin (cutRank T S)) K)}
  (hf : UniformFamily p.V (family T L R S) F A)
  (m : Memo I)

noncomputable def request (B : Finset I) : Kind K A → Option (List I)
  | .regular =>
    if h : finrank K A = 3 then Auxiliary.run hf B (.regular h)
    else if hx : (F.erase B).Nonempty then
      let X := hx.choose
      (m B).ask (cutRank T) X (X ∪ B)ᶜ
    else none
  | .dual => if h : finrank K A = 3 then Auxiliary.dualRun hf B h else none
  | .plus χ => if h : finrank K A = 2 then Auxiliary.run hf B (.plus χ h) else none

variable [Infinite K]

theorem request_regular (ht : T ≠ 0) (single : ∀ i j, SameComponent T i j)
    (hw : Witness T L R S) (hj : J ⊆ L) (ha : finrank K A ≤ 3)
    (hm : Ready T m (S \ J).card) (hb : B ∈ F) :
    (∀ w, request hf m B .regular = some w → Internal hf B .regular w) ∧
    (request hf m B .regular = none ↔ ¬ Viable hf B .regular) := by
  by_cases h : finrank K A = 3
  · rw [request,dite_eq_left h]
    exact ⟨(Auxiliary.solve_regular hf B h).1,(Auxiliary.solve_regular hf B h).2.1⟩
  have h₂ : finrank K A = 2 := by have := hf.lower; omega
  have hx : (F.erase B).Nonempty := by
    have hc := card_erase_add_one hb
    rw [hf.card,h₂,show familySize 2 = 15 from rfl] at hc
    exact card_pos.mp (by omega)
  rw [request,dite_eq_right h,dite_eq_left hx]
  obtain ⟨hne,hx'⟩ := mem_erase.mp hx.choose_spec
  have g := regular_interval_at hw ht single hf h₂ hb hx' hne
  have hr := regular_smaller hw hj hf hb hx' g
  rw [g.boundary.diff] at hr
  have hc := (hm B hr ⟨g.strong,_,_,g.boundary⟩).read single g.boundary
  exact ⟨fun w e => (g.internal w).mpr (hc.1 w e),hc.2.trans (not_congr g.viable.symm)⟩

theorem request_correct (ht : T ≠ 0) (single : ∀ i j, SameComponent T i j)
    (hw : Witness T L R S) (hj : J ⊆ L) (ha : finrank K A ≤ 3)
    (hm : Ready T m (S \ J).card) (hb : B ∈ F) (τ : Kind K A)
    (hτ : letI : CommRing A := hf.commRing; Legal τ) :
    (∀ w, request hf m B τ = some w → Internal hf B τ w) ∧
    (request hf m B τ = none ↔ ¬ Viable hf B τ) := by
  cases τ with
  | regular => exact request_regular hf m ht single hw hj ha hm hb
  | plus χ =>
    have h₂ : finrank K A = 2 := hτ
    rw [request,dite_eq_left h₂]
    exact ⟨(Auxiliary.solve_plus hf B χ h₂).1,(Auxiliary.solve_plus hf B χ h₂).2.1⟩
  | dual =>
    have h₃ : finrank K A = 3 := hτ.1
    rw [request,dite_eq_left h₃]
    exact ⟨(Auxiliary.solve_dual hf B h₃ hτ).1,(Auxiliary.solve_dual hf B h₃ hτ).2.1⟩

noncomputable def lists (B : Finset I) (τ : Kind K A) : List I :=
  let w := (request hf m B τ).getD []
  if w.length ≤ Fintype.card I then w else []

theorem lists_short (ht : T ≠ 0) (single : ∀ i j, SameComponent T i j)
    (hw : Witness T L R S) (hj : J ⊆ L) (ha : finrank K A ≤ 3)
    (hm : Ready T m (S \ J).card) : Short hf (lists hf m) := by
  apply shorten hf
  intro B hb τ hτ
  have hr := request_correct hf m ht single hw hj ha hm hb τ hτ.1
  cases he : request hf m B τ with
  | none => exact (hr.2.mp he hτ).elim
  | some w => simpa only [he,Option.getD_some] using hr.1 w he

end TTOrder.Search
