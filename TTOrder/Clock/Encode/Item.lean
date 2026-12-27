module

public import TTOrder.Clock.Encode.Path

/-! The item schedule advances the clock after each of the neutral edges
10, 12, ..., 8 + 4a. Both cuts at such an edge must pass the rank test. -/

@[expose] public section
namespace TTOrder.Encode

def ticks (a k : ℕ) := min (2 * a) ((k - 8) / 2)

theorem ticks_step (a k : ℕ) :
    ticks a (k+1) = ticks a k ∨ ticks a (k+1) = ticks a k + 1 := by
  unfold ticks
  omega

theorem ticks_color (a k t s : ℕ) (ht : t = ticks a k ∨ t = ticks a (k-1)) :
    itemColor a k ≠ if (2 * s + t) % 2 = 0 then 0 else 1 := by
  unfold ticks at ht
  unfold itemColor
  split_ifs <;> first | decide | omega

variable {I : Instance} {i : Item I} {s : ℕ}

def position (j : Bin I) (s t : ℕ) := j.val * clockPeriod I.B + (2 * s + t)

theorem position_lt (h : Valid3P I) (j : Bin I) (s t : ℕ) (ht : 2 * s + t ≤ 2 * I.B) :
    position j s t < clockSteps I :=
  (clockSlot_in_range h _ _ (by unfold clockPeriod; omega)).mpr ⟨j.isLt, .inl ht⟩

theorem good_item (h : Valid3P I) (D : Finset (Item I)) (j : Bin I)
    (hs : s + I.a i ≤ I.B) (k t : ℕ)
    (ht : t = ticks (I.a i) k ∨ t = ticks (I.a i) (k-1)) :
    Good (node (position j s t) (opened D i k)) := by
  have hu : 2 * s + t ≤ 2 * I.B := by unfold ticks at ht; omega
  exact good_opened h D (position_lt h j s t hu)
    (clockSlot_bin I.B j.val _ hu) (ticks_color _ _ _ _ ht)

/-- Read the first k vertices of one item, including any clock advances
triggered by those vertices. The two cuts are indexed by actual axis sets. -/
def itemPrefix (h : Valid3P I) (D : Finset (Item I)) (j : Bin I)
    (hs : s + I.a i ≤ I.B) : (k : ℕ) → k ≤ 4 * I.a i + 18 →
    Path (node (position j s 0) (opened D i 0))
      (node (position j s (ticks (I.a i) k)) (opened D i k))
  | 0, _ =>
    (Path.nil (good_item h D j hs 0 (ticks (I.a i) 0) (.inl rfl))).cast
      (by simp [ticks]) rfl
  | k+1, hk =>
    let u := itemPrefix h D j hs k (by omega)
    have hmid := good_item h D j hs (k+1) (ticks (I.a i) k) (.inr rfl)
    let v := u.append (Path.item hk (good_item h D j hs k _ (.inl rfl)) hmid)
    if he : ticks (I.a i) (k+1) = ticks (I.a i) k then
      v.cast rfl (by rw [he])
    else
      have hnext := (ticks_step (I.a i) k).resolve_left he
      have hp : position j s (ticks (I.a i) k) + 1 < clockSteps I := by
        change position j s (ticks (I.a i) k + 1) < _
        rw [← hnext]
        apply position_lt h
        unfold ticks
        omega
      let w := Path.clock hp hmid (good_item h D j hs (k+1) (ticks (I.a i) k + 1) (.inl hnext.symm))
      (v.append w).cast rfl (by rw [hnext]; rfl)

theorem opened_zero {D : Finset (Item I)} (hi : i ∉ D) : opened D i 0 = closed D := by
  funext j
  by_cases hj : j = i
  · simp [opened, closed, hj, hi]
  · simp [opened, hj]

theorem opened_full (D : Finset (Item I)) (i : Item I) :
    opened D i (4 * I.a i + 18) = closed (insert i D) := by
  funext j
  by_cases hj : j = i
  · simp [opened, closed, hj]
  · simp [opened, closed, hj]

/-- At completion all vertices of the item have been read. The clock is
again at a zero position, exactly twice the weight farther along. -/
def readItem (h : Valid3P I) (D : Finset (Item I)) (j : Bin I) (hi : i ∉ D)
    (hs : s + I.a i ≤ I.B) :
    Path (node (position j s 0) (closed D))
      (node (position j (s + I.a i) 0) (closed (insert i D))) :=
  (itemPrefix h D j hs _ le_rfl).cast (by rw [opened_zero hi]) (by
    rw [opened_full]
    congr 1
    unfold position ticks
    omega)

end TTOrder.Encode
