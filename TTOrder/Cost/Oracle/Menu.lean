module

public import TTOrder.Cost.Oracle.Sweep
public import TTOrder.Cost.Oracle.Sparse

/-! Enumerate a polynomial number of local probes at each layer for
fixed threshold. A probe on an outside axis is shared by every entry. -/

@[expose] public section
namespace TTOrder.Oracle
open Finset

variable {K I : Type} [Field K] {n : I → ℕ} {j m : ℕ} {S : Finset K}

abbrev Labels (S : Finset K) (j m : ℕ) := Fin j → Option (Fin m × ↥S)

def sparseRead (x : Labels S j m) (a : Fin m) : K :=
  ∑ t, match x t with
       | none => 0
       | some (b,v) => if a = b then v.val else 0

open scoped Classical in
theorem sparseRead_support_le (x : Labels S j m) :
    (univ.filter fun b => sparseRead x b ≠ 0).card ≤ j := by
  classical
  let U (t : Fin j) : Finset (Fin m) := (x t).elim ∅ (fun z => {z.1})
  have h (t : Fin j) : (U t).card ≤ 1 := by
    unfold U
    cases x t <;> simp
  have hs : (univ.filter fun b => sparseRead x b ≠ 0) ⊆ univ.biUnion U := by
    intro b hb
    by_contra hn
    apply (mem_filter.mp hb).2
    apply sum_eq_zero
    intro t ht
    have he : b ∉ U t := fun hm => hn (mem_biUnion.mpr ⟨t,ht,hm⟩)
    unfold U at he
    cases ee : x t with
    | none => rfl
    | some z => simp [ee] at he; simp [he]
  apply (card_le_card hs).trans
  apply card_biUnion_le.trans
  exact (sum_le_sum (fun t _ => h t)).trans (by simp)

theorem sparseRead_onto [DecidableEq K] (z : Fin m → K)
    (hc : (univ.filter fun b => z b ≠ 0).card ≤ j)
    (hs : ∀ b, z b ≠ 0 → z b ∈ S) : ∃ x : Labels S j m, sparseRead x = z := by
  let U := univ.filter fun b => z b ≠ 0
  let e := U.equivFin
  let enc (b : ↥U) : Fin m × ↥S :=
    (b.val,⟨z b.val,hs _ (mem_filter.mp b.property).2⟩)
  let x : Labels S j m := fun t =>
    if h : t.val < U.card then some (enc (e.symm ⟨t.val,h⟩)) else none
  refine ⟨x,?_⟩
  funext a
  unfold sparseRead
  by_cases ha : z a = 0
  · rw [ha]
    apply sum_eq_zero
    intro t _
    dsimp [x]
    by_cases h : t.val < U.card
    · rw [dite_eq_left h]
      let b := e.symm ⟨t.val,h⟩
      have hn : a ≠ b.val := fun he => (mem_filter.mp b.property).2 (he ▸ ha)
      exact ite_eq_right hn
    · rw [dite_eq_right h]
  · let b : ↥U := ⟨a,mem_filter.mpr ⟨mem_univ _,ha⟩⟩
    let s := Fin.castLE hc (e b)
    rw [sum_eq_single s]
    · have h : s.val < U.card := (e b).isLt
      have he : (⟨s.val,h⟩ : Fin U.card) = e b := rfl
      dsimp only [x]
      rw [dite_eq_left h,he,e.symm_apply_apply]
      simp [enc,b]
    · intro t _ ht
      dsimp only [x]
      by_cases h : t.val < U.card
      · rw [dite_eq_left h]
        have hn : a ≠ (e.symm ⟨t.val,h⟩).val := by
          intro he
          have hkey : b = e.symm ⟨t.val,h⟩ := Subtype.ext he
          have heq := congrArg e hkey
          rw [e.apply_symm_apply] at heq
          exact ht (Fin.ext (congrArg (@Fin.val U.card) heq.symm))
        exact ite_eq_right hn
      · rw [dite_eq_right h]
    · simp

variable [DecidableEq I]

noncomputable def menu (n : I → ℕ) (j : ℕ) (L R : Finset I) (S : Finset K) :
    Menu K n j := by
  classical
  intro i
  exact if i ∈ L then
      univ.image fun r : Fin j → Fin (n i) => fun a (_ : Fin j) b => if b = r a then 1 else 0
    else if i ∈ R then
      univ.image fun c : Fin j → Fin (n i) => fun (_ : Fin j) a b => if b = c a then 1 else 0
    else
      univ.image fun x : Labels S j (n i) => fun (_ _ : Fin j) => sparseRead x

theorem menu_card (n : I → ℕ) (L R : Finset I) (hs : j < S.card) (i : I) :
    (menu n j L R S i).card ≤ (n i * S.card + 1) ^ j := by
  classical
  have hle : n i ≤ n i * S.card + 1 := by
    have := Nat.mul_le_mul_left (n i) (show 1 ≤ S.card by omega)
    omega
  unfold menu
  split
  · apply card_image_le.trans
    simpa using Nat.pow_le_pow_left hle j
  split
  · apply card_image_le.trans
    simpa using Nat.pow_le_pow_left hle j
  · apply card_image_le.trans
    simp [Labels]

end TTOrder.Oracle
