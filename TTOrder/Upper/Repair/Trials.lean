module

public import TTOrder.Upper.Repair.Insert
public import TTOrder.Upper.Selection.Dominance

/-! Enumerate the candidate, gap and common type. The stored orders
can be arbitrary successful orders for their respective types. -/

@[expose] public section
namespace TTOrder.Repair

open Module Finset Product Selection

variable {I K : Type} [Fintype I] [DecidableEq I] [Field K] {n : I → ℕ}
  {T : Tensor K n} {L R S Z : Finset I} {F : Finset (Finset I)}
  {p : Pivot T (outer T L R S) Sᶜ (cutRank T S)}
  {A : Subalgebra K (Matrix (Fin (cutRank T S)) (Fin (cutRank T S)) K)}
  (hf : UniformFamily p.V (family T L R S) F A)

def Covers (Y : Finset (Kind K A)) : Prop :=
  F.card * Y.card ≤ 72 ∧ ∀ B ∈ F, ∀ τ, Viable hf B τ → τ ∈ Y

def Full (Y : Finset (Kind K A)) : Prop :=
  F.card * Y.card ≤ 72 ∧
  (letI : CommRing A := hf.commRing; ∀ τ : Kind K A, Legal τ → τ ∈ Y)

theorem full_covers {Y : Finset (Kind K A)} (h : Full hf Y) : Covers hf Y :=
  ⟨h.1,fun _ _ τ hv => h.2 τ hv.1⟩

theorem full_exists (ha : finrank K A ≤ 3) : ∃ Y, Full hf Y := by
  classical
  let : CommRing A := hf.commRing
  have hlo := hf.lower
  rcases (by omega : finrank K A = 2 ∨ finrank K A = 3) with he|he
  · obtain ⟨hfin,hc⟩ := two_character_bound he
    let : Fintype (A →ₐ[K] K) := Fintype.ofFinite _
    let P := (univ : Finset (A →ₐ[K] K)).image (Kind.plus (K := K) (A := A))
    have hp : P.card ≤ 2 := card_image_le.trans (by rwa [card_univ,← Nat.card_eq_fintype_card])
    refine ⟨insert Kind.regular P,?_,?_⟩
    · have h := card_insert_le Kind.regular P
      rw [hf.card,he,show familySize 2 = 15 by rfl]
      omega
    · intro τ h
      cases τ with
      | regular => exact mem_insert_self ..
      | plus χ => exact mem_insert_of_mem (mem_image.mpr ⟨χ,mem_univ _,rfl⟩)
      | dual => exact (by have h' : finrank K A = 3 := h.1; omega)
  · refine ⟨{Kind.regular,Kind.dual},?_,?_⟩
    · rw [hf.card,he,show familySize 3 = 36 by rfl,card_pair (by simp)]
    · intro τ h
      cases τ with
      | regular | dual => simp
      | plus χ => exact (by have h' : finrank K A = 2 := h; omega)

theorem cover_types (ha : finrank K A ≤ 3) : ∃ Y, Covers hf Y := by
  obtain ⟨Y,hY⟩ := full_exists hf ha
  exact ⟨Y,full_covers hf hY⟩

def Stored (orders : Finset I → Kind K A → List I) : Prop :=
  ∀ B ∈ F, ∀ τ, Viable hf B τ → Internal hf B τ (orders B τ)

theorem stored_exists : ∃ orders, Stored hf orders := by
  classical
  let orders (B : Finset I) (τ : Kind K A) :=
    if h : Viable hf B τ then h.2.choose else []
  refine ⟨orders,fun B _ τ h => ?_⟩
  dsimp only [orders]
  rw [dite_eq_left h]
  exact h.2.choose_spec

noncomputable def trials {Y : Finset (Kind K A)} (_ : Covers hf Y)
    (orders : Finset I → Kind K A → List I) (Z : Finset I) (w : List I) : Finset (List I) :=
  ((F ×ˢ Y) ×ˢ range (w.length + 1)).image fun m =>
    spliceOrder w m.1.1 m.2 (orders m.1.1 m.1.2) (orders Z m.1.2)

theorem trials_bound {Y : Finset (Kind K A)} (hy : Covers hf Y)
    (orders : Finset I → Kind K A → List I) (Z : Finset I) (w : List I) :
    (trials hf hy orders Z w).card ≤ 72 * (w.length + 1) := by
  apply card_image_le.trans
  rw [card_product,card_product,card_range]
  exact Nat.mul_le_mul_right _ hy.1

theorem mem_trials {Y : Finset (Kind K A)} (hy : Covers hf Y)
    (orders : Finset I → Kind K A → List I) (Z : Finset I) (w : List I)
    {B : Finset I} {τ : Kind K A} {t : ℕ} (hb : B ∈ F) (hi : Viable hf B τ)
    (ht : t ≤ w.length) :
    spliceOrder w B t (orders B τ) (orders Z τ) ∈ trials hf hy orders Z w :=
  mem_image.mpr ⟨((B,τ),t), mem_product.mpr ⟨mem_product.mpr ⟨hb,hy.2 B hb τ hi⟩,
    mem_range.mpr (Nat.lt_succ_of_le ht)⟩,rfl⟩

end TTOrder.Repair
