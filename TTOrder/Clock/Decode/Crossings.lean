module

public import TTOrder.Clock.Decode.Paths

/-! At an active cut the clock and one item exhaust both crossing edges.
We keep the color in each crossing, including at a parallel clock step. -/

@[expose] public section
namespace TTOrder.Decode

variable {I : Instance} {K : Type} [Field K] {S : Finset (Axis I)}
  {i : Item I} {t : Track I} {k : ℕ}

abbrev Hit (S : Finset (Axis I)) := Σ c : Color, Crossing S c

def track (x : Hit S) : Track I := x.2.val.val.1

def pos (x : Hit S) : ℕ := x.2.val.val.2.val

def Change.hit (hc : Change S t k) {c : Color} (he : c ∈ stepWord I t k) : Hit S := by
  refine ⟨c, ⟨⟨t, ⟨k, hc.1⟩⟩, he⟩, ?_⟩
  have hn := hc.2
  simp only [side, dite_eq_left hc.1.le, dite_eq_left (show k + 1 ≤ steps I t from hc.1)] at hn
  exact hn

theorem Change.exists_hit (hc : Change S t k) :
    ∃ x : Hit S, track x = t ∧ pos x = k := by
  have hn : (stepWord I t k).Nonempty := by
    cases t with
    | some i => exact Finset.singleton_nonempty _
    | none =>
      simp only [stepWord, clockSlot]
      split <;> simp
  obtain ⟨c, he⟩ := hn
  exact ⟨hc.hit he, rfl, rfl⟩

theorem hit_card (S : Finset (Axis I)) :
    Fintype.card (Hit S) = crossCount S 0 + crossCount S 1 + crossCount S neutral := by
  rw [Fintype.card_sigma, Fin.sum_univ_three]
  rfl

theorem hit_budget (h : Valid3P I) (ho : Oriented S false) (hr : cutRank (gadget K I) S ≤ 5) :
    Fintype.card (Hit S) ≤ 2 ∧ Function.Injective (@Sigma.fst Color (Crossing S)) ∧
      cutRank (gadget K I) S = Fintype.card (Hit S) + 3 := by
  obtain ⟨h₀, h₁, h₂, ht⟩ := (rank_separated_le_five K h _ ho.separated).mp hr
  rw [hit_card]
  refine ⟨ht, ?_, ?_⟩
  · rintro ⟨c, u⟩ ⟨d, v⟩ he
    change c = d at he
    subst d
    have hb : crossCount S c ≤ 1 := by
      rcases (by decide : ∀ c : Color, c = 0 ∨ c = 1 ∨ c = neutral) c with rfl | rfl | rfl
      · exact h₀
      · exact h₁
      · exact h₂
    rw [Fintype.card_le_one_iff.mp hb u v]
  · have hp (n : ℕ) (hn : n ≤ 1) : 2 ^ n = n + 1 := by
      rcases (show n = 0 ∨ n = 1 by omega) with rfl | rfl <;> decide
    rw [rank_separated K h _ ho.separated, sectorCost, hp _ h₀, hp _ h₁, hp _ h₂]
    omega

theorem exhaust {x y : Hit S} (h : Fintype.card (Hit S) ≤ 2) (hne : x ≠ y) :
    Fintype.card (Hit S) = 2 ∧ ∀ z : Hit S, z = x ∨ z = y := by
  classical
  have he : ({x, y} : Finset (Hit S)) = Finset.univ :=
    Finset.eq_of_subset_of_card_le (Finset.subset_univ _) (by
      rw [Finset.card_pair hne, Finset.card_univ]
      exact h)
  constructor
  · rw [← Finset.card_univ, ← he, Finset.card_pair hne]
  · intro z
    have hz : z ∈ ({x, y} : Finset (Hit S)) := he.symm ▸ Finset.mem_univ _
    simpa using hz

/-- Consequences of the two occupied edges. The first two properties
hold at every active time, including times between demands. -/
structure Forced (K : Type) [Field K] (S : Finset (Axis I)) (i : Item I) : Prop where
  exclusive : ∀ j, Active S j → j = i
  outside : count S (clock I) % clockPeriod I.B ≤ 2 * I.B
  different : itemColor (I.a i) (count S (item i)) ∉ clockSlot I.B (count S (clock I))
  rank : cutRank (gadget K I) S = 5

theorem Active.forced (ha : Active S i) (h : Valid3P I) (ho : Oriented S false)
    (hr : cutRank (gadget K I) S ≤ 5) : Forced K S i := by
  obtain ⟨hb, hinj, hrank⟩ := hit_budget h ho hr
  obtain ⟨p, hp⟩ := clock_change h ho
  obtain ⟨k, hk⟩ := ha.change
  obtain ⟨x, hxt, hxp⟩ := hp.exists_hit
  let y := hk.hit (c := itemColor (I.a i) (k + 1)) (Finset.mem_singleton_self _)
  have hyt : track y = some i := rfl
  have hne : x ≠ y := fun he => by rw [he, hyt] at hxt; contradiction
  obtain ⟨hcard, hall⟩ := exhaust hb hne
  have hc (z : Hit S) (hz : track z = none) : z = x :=
    (hall z).resolve_right fun he => by rw [he, hyt] at hz; contradiction
  have hi (z : Hit S) (j : Item I) (hz : track z = some j) : z = y :=
    (hall z).resolve_left fun he => by rw [he, hxt] at hz; contradiction
  have hcpos : count S (clock I) = p := by
    apply hp.clock_position ho
    intro q hq
    obtain ⟨z, hzt, hzq⟩ := hq.exists_hit
    rw [hc z hzt, hxp] at hzq
    exact hzq.symm
  have hecol : itemColor (I.a i) (k + 1) = itemColor (I.a i) (count S (item i)) := by
    apply hk.item_color
    intro q hq
    obtain ⟨z, hzt, hzq⟩ := hq.exists_hit
    rw [hi z i hzt] at hzq
    exact hzq.symm
  have hcolor (c : Color) (he : c ∈ clockSlot I.B p) : c = x.1 :=
    congrArg Sigma.fst (hc (hp.hit he) rfl)
  constructor
  · intro j hj
    obtain ⟨q, hq⟩ := hj.change
    obtain ⟨z, hzt, _⟩ := hq.exists_hit
    rw [hi z j hzt, hyt] at hzt
    exact (Option.some.inj hzt).symm
  · rw [hcpos]
    have hmod := Nat.mod_lt p (show 0 < clockPeriod I.B by unfold clockPeriod; omega)
    have hq : clockPeriod I.B = 2 * I.B + 2 := rfl
    by_contra hn
    have ht : clockSlot I.B p = {1, neutral} := by
      rw [clockSlot, ite_eq_left (by omega)]
    have e := (hcolor 1 (by simp [ht])).trans (hcolor neutral (by simp [ht])).symm
    exact (by decide : (1 : Color) ≠ neutral) e
  · rw [hcpos, ← hecol]
    intro he
    exact hne (hinj (hcolor _ he).symm)
  · omega

theorem Forced.parity (hf : Forced K S i) {r : ℕ} (hr : r ≤ 2 * I.a i)
    (he : count S (item i) = 9 + 2 * r) :
    count S (clock I) % 2 = r % 2 := by
  have hn := hf.different
  have hm := hf.outside
  rw [he, itemColor_demand _ _ hr, clockSlot, ite_eq_right (by omega), Finset.mem_singleton] at hn
  split_ifs at hn <;> first | contradiction | omega

end TTOrder.Decode
