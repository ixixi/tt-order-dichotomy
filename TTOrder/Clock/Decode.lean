module

public import TTOrder.Clock.Decode.Times

/-! Decode a width-five order in §8. Count half-open intervals so that
consecutive items may share a clock position at their endpoints. -/

@[expose] public section
namespace TTOrder

variable {I : Instance} {K : Type} [Field K] {w : List (Axis I)}

namespace Decode

variable {i j : Item I}

def Run.used (r : Run w i) : Finset ℕ :=
  Finset.Ico (position w r.first) (position w r.last)

theorem Run.used_card (r : Run w i) : 2 * I.a i ≤ r.used.card := by
  rw [Run.used, Nat.card_Ico]
  have := r.length
  omega

theorem Run.disjoint (r : Run w i) (s : Run w j) (d : Directed K w) (h : Valid3P I)
    (hne : i ≠ j) : Disjoint r.used s.used := by
  apply Finset.disjoint_left.mpr
  intro p hp hq
  obtain ⟨hr₁, hr₂⟩ := Finset.mem_Ico.mp hp
  obtain ⟨hs₁, hs₂⟩ := Finset.mem_Ico.mp hq
  rcases le_total r.first s.first with hrs | hsr
  · exact hr₂.not_ge ((position_mono _ (r.before s d h hne hrs).le).trans hs₁)
  · exact hs₂.not_ge ((position_mono _ (s.before r d h hne.symm hsr).le).trans hr₁)

def allocated (runs : ∀ i, Run w i) (h : Valid3P I) (i : Item I) : Bin I := (runs i).bin h

theorem capacity (d : Directed K w) (h : Valid3P I) (runs : ∀ i, Run w i) (b : Bin I) :
    (∑ i, if allocated runs h i = b then I.a i else 0) ≤ I.B := by
  let A := Finset.univ.filter fun i => allocated runs h i = b
  let X := fun i => (runs i).used
  let lo := b.val * clockPeriod I.B
  have hd : (A : Set (Item I)).PairwiseDisjoint X :=
    fun i _ j _ hne => (runs i).disjoint (runs j) d h hne
  have hs : A.biUnion X ⊆ Finset.Ico lo (lo + 2 * I.B) := by
    intro p hp
    obtain ⟨i, hi, hpi⟩ := Finset.mem_biUnion.mp hp
    have he : (runs i).bin h = b := (Finset.mem_filter.mp hi).2
    have hb := (runs i).bounds d h
    rw [he] at hb
    obtain ⟨hl, hu⟩ := Finset.mem_Ico.mp hpi
    exact Finset.mem_Ico.mpr ⟨hb.1.trans hl, hu.trans_le hb.2⟩
  have hc : 2 * (∑ i ∈ A, I.a i) ≤ 2 * I.B := by
    rw [Finset.mul_sum]
    calc
      _ ≤ ∑ i ∈ A, (X i).card := Finset.sum_le_sum fun i _ => (runs i).used_card
      _ = (A.biUnion X).card := (Finset.card_biUnion hd).symm
      _ ≤ (Finset.Ico lo (lo + 2 * I.B)).card := Finset.card_le_card hs
      _ = 2 * I.B := by rw [Nat.card_Ico]; omega
  unfold A at hc
  rw [Finset.sum_filter] at hc
  omega

theorem packing_of_capacity (h : Valid3P I) (b : Item I → Bin I)
    (hc : ∀ j, (∑ i, if b i = j then I.a i else 0) ≤ I.B) : Packing I b := by
  let load := fun j => ∑ i, if b i = j then I.a i else 0
  have ht : (∑ j, load j) = ∑ _j : Bin I, I.B := by
    unfold load
    rw [Finset.sum_comm]
    simp [Bin, h.2.2.2]
  exact fun j => (Finset.sum_eq_sum_iff_of_le (fun k _ => hc k)).mp ht j (Finset.mem_univ j)

end Decode

/-- Every order of width at most five yields a packing of the original item IDs. -/
theorem decode_good_order (h : Valid3P I) (hw : Fits (gadget K I) 5 w) : ∃ b, Packing I b := by
  obtain ⟨v, d, _⟩ := Decode.directed_of_fits h (by decide) le_rfl hw
  let runs := fun i => Classical.choice (d.has_run h i)
  exact ⟨Decode.allocated runs h, Decode.packing_of_capacity h _ (Decode.capacity d h runs)⟩

/-- Even the first demand of one item forces a cut of rank five. -/
theorem no_width_four (K : Type) [Field K] {I : Instance} (h : Valid3P I) :
    ¬ HasOrder (gadget K I) 4 := by
  rintro ⟨w, hw⟩
  obtain ⟨v, d, hv⟩ := Decode.directed_of_fits h (by decide) (by decide) hw
  have hm := h.1
  let i : Item I := ⟨0, by omega⟩
  obtain ⟨t, ht⟩ := d.demand i (Nat.zero_le _)
  have hr := (d.forced h ht.1 (ht.active (Nat.zero_le _))).rank
  have hu := hv.2.2.2 t ht.1
  omega

end TTOrder
