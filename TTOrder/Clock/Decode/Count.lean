module

public import TTOrder.Clock.Split

/-! Count ordinary vertices in a cut by their positions on a path. -/

@[expose] public section
namespace TTOrder.Decode

variable {I : Instance} {n : ℕ} {S U : Finset (Axis I)}

/-- Read count for the ordinary vertices indexed by f. -/
def count (S : Finset (Axis I)) (f : Fin n → Ordinary I) : ℕ :=
  (Finset.univ.filter fun p => Sum.inl (f p) ∈ S).card

def item (i : Item I) (p : Fin (4 * I.a i + 18)) : Ordinary I := .inr ⟨i, p⟩

def clock (I : Instance) (p : Fin (clockSteps I - 1)) : Ordinary I := .inl p

theorem item_inj (i : Item I) : Function.Injective (item i) := by
  intro p q he
  simpa [item] using he

theorem clock_inj : Function.Injective (clock I) :=
  fun _ _ he => Sum.inl.inj he

variable {f : Fin n → Ordinary I}

theorem count_mono (f : Fin n → Ordinary I) (hs : S ⊆ U) :
    count S f ≤ count U f := by
  apply Finset.card_le_card
  exact fun _ hp => Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs (Finset.mem_filter.mp hp).2⟩

theorem count_insert (hf : Function.Injective f) (S : Finset (Axis I)) (a : Axis I) :
    count (insert a S) f ≤ count S f + 1 := by
  let A := Finset.univ.filter fun p => Sum.inl (f p) ∈ S
  by_cases ha : ∃ p, Sum.inl (f p) = a
  · obtain ⟨p, rfl⟩ := ha
    apply le_trans _ (Finset.card_insert_le p A)
    apply Finset.card_le_card
    intro q hq
    rcases Finset.mem_insert.mp (Finset.mem_filter.mp hq).2 with he | hm
    · exact Finset.mem_insert.mpr (.inl (hf (Sum.inl.inj he)))
    · exact Finset.mem_insert.mpr (.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm⟩))
  · apply le_trans _ (Nat.le_succ (count S f))
    apply Finset.card_le_card
    intro q hq
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (Finset.mem_insert.mp (Finset.mem_filter.mp hq).2).resolve_left fun he => ha ⟨q, he⟩⟩

theorem count_compl (S : Finset (Axis I)) (f : Fin n → Ordinary I) :
    count S f + count Sᶜ f = n := by
  simpa [count] using Finset.card_filter_add_card_filter_not
    (s := Finset.univ) (fun p => Sum.inl (f p) ∈ S)

theorem count_le_ordinary (S : Finset (Axis I)) (hf : Function.Injective f) :
    count S f ≤ (ordinaryAt S).card := by
  refine Finset.card_le_card_of_injOn f ?_ hf.injOn
  exact fun _ hp => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2⟩

theorem count_prefix {k : ℕ} (hk : k ≤ n)
    (h : ∀ p, Sum.inl (f p) ∈ S ↔ p.val < k) : count S f = k := by
  unfold count
  rw [← Finset.card_range k]
  refine Finset.card_bij (fun p _ => p.val) ?_ ?_ ?_
  · exact fun p hp => Finset.mem_range.mpr ((h p).mp (Finset.mem_filter.mp hp).2)
  · exact fun _ _ _ _ he => Fin.ext he
  · intro x hx
    have hlt := Finset.mem_range.mp hx
    exact ⟨⟨x, hlt.trans_le hk⟩, Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, (h _).mpr hlt⟩, rfl⟩

/-- The full interval from the first to the last demand, including neutral edges. -/
def Active (S : Finset (Axis I)) (i : Item I) : Prop :=
  9 ≤ count S (item i) ∧ count S (item i) ≤ 9 + 4 * I.a i

variable {i : Item I}

theorem Active.central (hs : Active S i) : CentralCut S := by
  have h₁ := count_le_ordinary S (item_inj i)
  have h₂ := count_le_ordinary Sᶜ (item_inj i)
  have h₃ := count_compl S (item i)
  unfold Active at hs
  constructor <;> omega

variable {w : List (Axis I)} {t u : ℕ}

theorem count_succ (hf : Function.Injective f) (ht : t < w.length) :
    count (cutAt ∅ w (t + 1)) f ≤ count (cutAt ∅ w t) f + 1 := by
  rw [prefix_succ ht]
  exact count_insert hf _ _

theorem exists_count (hf : Function.Injective f) (hw : w.toFinset = Finset.univ)
    {k : ℕ} (hk : k ≤ n) : ∃ t ≤ w.length, count (cutAt ∅ w t) f = k := by
  suffices ∀ u ≤ w.length, k ≤ count (cutAt ∅ w u) f →
      ∃ t ≤ u, count (cutAt ∅ w t) f = k by
    exact this _ le_rfl (by simpa [count, cutAt, hw] using hk)
  intro u hu hl
  induction u with
  | zero =>
    exact ⟨0, le_rfl, le_antisymm (by simp [cutAt, count]) hl⟩
  | succ u ih =>
    by_cases he : k ≤ count (cutAt ∅ w u) f
    · obtain ⟨t, ht, h⟩ := ih (by omega) he
      exact ⟨t, by omega, h⟩
    · have := count_succ hf (show u < w.length by omega)
      exact ⟨u + 1, le_rfl, by omega⟩

theorem count_time_lt (h : count (cutAt ∅ w t) f < count (cutAt ∅ w u) f) : t < u :=
  lt_of_not_ge fun he => h.not_ge (count_mono f (prefix_mono he))

theorem Active.between (ht : Active (cutAt ∅ w t) i) (hu : Active (cutAt ∅ w u) i)
    {v : ℕ} (hv : t ≤ v) (hv' : v ≤ u) : Active (cutAt ∅ w v) i :=
  ⟨ht.1.trans (count_mono _ (prefix_mono hv)), (count_mono _ (prefix_mono hv')).trans hu.2⟩

end TTOrder.Decode
