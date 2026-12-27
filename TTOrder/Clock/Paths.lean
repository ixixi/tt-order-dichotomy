module

public import TTOrder.Clock.Instance

/-! The paths in §8. Steps have zero-based positions. For the item word
we also use the one-based edge number, equal to the number of read vertices
for a prefix cut. Parallel edges are distinguished by their colors. -/

@[expose] public section
namespace TTOrder

abbrev Color := Fin 3
abbrev neutral : Color := 2

/-- The two outer runs of four pairs (N,1) flank the repeated (N,0,N,1). -/
def itemColor (a j : ℕ) : Color :=
  if j % 2 = 0 then neutral
  else if 9 ≤ j ∧ j ≤ 9 + 4 * a ∧ j % 4 = 3 then 0 else 1

theorem itemColor_reverse (a j : ℕ) (hj : 1 ≤ j) (hu : j ≤ 4 * a + 17) :
    itemColor a (4 * a + 18 - j) = itemColor a j := by
  unfold itemColor
  split_ifs <;> first | rfl | omega

theorem itemColor_demand (a r : ℕ) (h : r ≤ 2 * a) :
    itemColor a (9 + 2 * r) = if r % 2 = 0 then 1 else 0 := by
  unfold itemColor
  split_ifs <;> first | rfl | omega

theorem itemColor_eleven {a : ℕ} (ha : 0 < a) : itemColor a 11 = 0 :=
  itemColor_demand a 1 (by omega)

def clockPeriod (B : ℕ) := 2 * B + 2

/-- Normal positions alternate. The separator has two edges of colors 1 and N. -/
def clockSlot (B p : ℕ) : Finset Color :=
  if p % clockPeriod B = 2 * B + 1 then {1, neutral}
  else {if p % 2 = 0 then 0 else 1}

theorem clockSlot_bin (B j r : ℕ) (hr : r ≤ 2 * B) :
    clockSlot B (j * clockPeriod B + r) = {if r % 2 = 0 then 0 else 1} := by
  have hq : 2 ∣ clockPeriod B := ⟨B + 1, by unfold clockPeriod; omega⟩
  have hm : (j * clockPeriod B + r) % clockPeriod B = r := by
    rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (by unfold clockPeriod; omega)]
  unfold clockSlot
  rw [← Nat.mod_mod_of_dvd (j * clockPeriod B + r) hq, hm, ite_eq_right (by omega)]

theorem clockSlot_separator (B j : ℕ) :
    clockSlot B (j * clockPeriod B + (2 * B + 1)) = {1, neutral} := by
  unfold clockSlot
  rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (by unfold clockPeriod; omega), ite_eq_left rfl]

theorem clockSlot_zero (B : ℕ) : clockSlot B 0 = {0} := by
  simpa using clockSlot_bin B 0 0 (by omega)

private theorem clockSlot_parity (B p : ℕ) {c : Color} (hc : c ∈ clockSlot B p) :
    (c = 0 ↔ p % 2 = 0) := by
  unfold clockSlot at hc
  split at hc
  · rename_i he
    have hq : 2 ∣ clockPeriod B := ⟨B + 1, by unfold clockPeriod; omega⟩
    have hodd := Nat.mod_mod_of_dvd p hq
    rw [he] at hodd
    simp only [Finset.mem_insert, Finset.mem_singleton] at hc
    rcases hc with rfl | rfl <;> simp [neutral] <;> omega
  · rw [Finset.mem_singleton] at hc
    subst c
    split <;> simp_all

def clockSteps (I : Instance) := I.m * clockPeriod I.B - 1

theorem clockSteps_ge {I : Instance} (h : Valid3P I) : 7 ≤ clockSteps I := by
  have ht := Nat.le_mul_of_pos_left (clockPeriod I.B) h.1
  have hb := h.three_le_B
  unfold clockSteps
  unfold clockPeriod at *
  omega

theorem clockSteps_succ {I : Instance} (h : Valid3P I) :
    clockSteps I + 1 = I.m * clockPeriod I.B := by
  have ht := clockSteps_ge h
  unfold clockSteps at *
  omega

/-- The last bin has no trailing separator. -/
theorem clockSlot_in_range {I : Instance} (h : Valid3P I) (j r : ℕ)
    (hr : r < clockPeriod I.B) :
    j * clockPeriod I.B + r < clockSteps I ↔
      j < I.m ∧ (r ≤ 2 * I.B ∨ j + 1 < I.m) := by
  have eq := clockSteps_succ h
  have hq : 0 < clockPeriod I.B := by unfold clockPeriod; omega
  have hq' : clockPeriod I.B = 2 * I.B + 2 := rfl
  constructor
  · intro he
    have hj : j < I.m := Nat.lt_of_mul_lt_mul_right (a := clockPeriod I.B) (by omega)
    refine ⟨hj, ?_⟩
    by_cases hj' : j + 1 < I.m
    · exact .inr hj'
    rw [show I.m = j + 1 by omega, Nat.succ_mul] at eq
    omega
  · rintro ⟨hj, h'⟩
    have hle := Nat.mul_le_mul_right (clockPeriod I.B) hj
    rw [Nat.succ_mul] at hle
    rcases h' with h' | h'
    · omega
    have hlt := Nat.mul_lt_mul_of_pos_right h' hq
    rw [Nat.succ_mul] at hlt
    omega

abbrev Ordinary (I : Instance) :=
  Fin (clockSteps I - 1) ⊕ (Σ i : Item I, Fin (4 * I.a i + 18))
abbrev Vertex (I : Instance) := Ordinary I ⊕ Bool
abbrev Axis (I : Instance) := Ordinary I ⊕ (Bool × Fin 3)

theorem card_ordinary {I : Instance} (h : Valid3P I) :
    Fintype.card (Ordinary I) = 6 * I.m * I.B + 56 * I.m - 2 := by
  have hc := clockSteps_succ h
  have hp := clockSteps_ge h
  unfold clockPeriod at hc
  rw [Nat.mul_add, Nat.mul_left_comm, Nat.mul_comm I.m 2] at hc
  simp only [Ordinary, Item, Fintype.card_sum, Fintype.card_fin, Fintype.card_sigma,
    Finset.sum_add_distrib, ← Finset.mul_sum, h.2.2.2, Finset.sum_const, Finset.card_univ,
    smul_eq_mul, Nat.mul_assoc 6, Nat.mul_comm (3 * I.m) 18]
  omega

theorem card_axis {I : Instance} (h : Valid3P I) :
    Fintype.card (Axis I) = 6 * I.m * I.B + 56 * I.m + 4 := by
  have hm := h.1
  rw [Fintype.card_sum, card_ordinary h, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]
  omega

/-- None is the clock. Each item ID gives a separate track. -/
abbrev Track (I : Instance) := Option (Item I)

def steps (I : Instance) : Track I → ℕ
  | none => clockSteps I
  | some i => 4 * I.a i + 17

abbrev Step (I : Instance) := Σ t : Track I, Fin (steps I t)

def stepWord (I : Instance) (t : Track I) (p : ℕ) : Finset Color :=
  match t with
  | none => clockSlot I.B p
  | some i => {itemColor (I.a i) (p + 1)}

def stepColors {I : Instance} (e : Step I) : Finset Color := stepWord I e.1 e.2.val

abbrev Edge (I : Instance) (c : Color) := {e : Step I // c ∈ stepColors e}

theorem consecutive_disjoint (I : Instance) (t : Track I) (p : ℕ) (c : Color)
    (h : c ∈ stepWord I t p) : c ∉ stepWord I t (p + 1) := by
  intro h'
  cases t with
  | none =>
    have h₁ := clockSlot_parity I.B p h
    have h₂ := clockSlot_parity I.B (p + 1) h'
    by_cases hzero : c = 0
    · have := h₁.mp hzero
      have := h₂.mp hzero
      omega
    · have := mt h₁.mpr hzero
      have := mt h₂.mpr hzero
      omega
  | some i =>
    simp only [stepWord, Finset.mem_singleton] at h h'
    have eq := h.symm.trans h'
    unfold itemColor at eq
    split_ifs at eq <;> first | omega | contradiction

/-- The two clock endpoints are the only vertices represented by a Boolean. -/
def vertexAt (I : Instance) (t : Track I) (p : ℕ) (hp : p ≤ steps I t) : Vertex I :=
  match t with
  | none =>
    if hs : p = 0 then .inr false
    else if ht : p = clockSteps I then .inr true
    else .inl (.inl ⟨p - 1, by simp only [steps] at hp; omega⟩)
  | some i => .inl (.inr ⟨i, ⟨p, by simp only [steps] at hp; omega⟩⟩)

def vertexTrack {I : Instance} : Vertex I → Track I
  | .inl (.inr ⟨i, _⟩) => some i
  | _ => none

def vertexPos {I : Instance} : Vertex I → ℕ
  | .inl (.inl p) => p.val + 1
  | .inl (.inr ⟨_, p⟩) => p.val
  | .inr false => 0
  | .inr true => clockSteps I

@[simp] theorem vertexTrack_at (I : Instance) (t : Track I) (p : ℕ) (hp : p ≤ steps I t) :
    vertexTrack (vertexAt I t p hp) = t := by
  cases t <;> simp only [vertexAt] <;> (try split_ifs) <;> rfl

@[simp] theorem vertexPos_at (I : Instance) (t : Track I) (p : ℕ) (hp : p ≤ steps I t) :
    vertexPos (vertexAt I t p hp) = p := by
  cases t <;> simp only [vertexAt] <;> (try split_ifs) <;> simp only [vertexPos] <;> omega

def stepEnd {I : Instance} (e : Step I) (side : Bool) : Vertex I :=
  vertexAt I e.1 (e.2.val + side.toNat)
    (by have := e.2.isLt; cases side <;> simp)

def edgeEnd {I : Instance} {c : Color} (x : Edge I c × Bool) : Vertex I :=
  stepEnd x.1.val x.2

/-- All endpoints in a given color are distinct, even with the two
parallel edges at a separator. This also excludes loops. -/
theorem colors_matching (I : Instance) (c : Color) : Function.Injective (@edgeEnd I c) := by
  rintro ⟨⟨⟨t, p⟩, hp⟩, b⟩ ⟨⟨⟨u, q⟩, hq⟩, d⟩ he
  have ht := congrArg vertexTrack he
  have hv := congrArg vertexPos he
  simp only [edgeEnd, stepEnd, vertexTrack_at, vertexPos_at] at ht hv
  subst u
  change c ∈ stepWord I t p.val at hp
  change c ∈ stepWord I t q.val at hq
  cases b <;> cases d <;> simp only [Bool.toNat_false, Bool.toNat_true] at hv
  · cases Fin.ext (show p.val = q.val by omega)
    rfl
  · rw [show p.val = q.val + 1 by omega] at hp
    exact (consecutive_disjoint I t q.val c hq hp).elim
  · rw [show q.val = p.val + 1 by omega] at hq
    exact (consecutive_disjoint I t p.val c hp hq).elim
  · cases Fin.ext (show p.val = q.val by omega)
    rfl

private def segment {α : Type} (f : ℕ → α) (k n : ℕ) : List α :=
  List.ofFn fun i : Fin n => f (k + i.val)

private theorem segment_add {α : Type} (f : ℕ → α) (k m n : ℕ) :
    segment f k (m + n) = segment f k m ++ segment f (k + m) n := by
  unfold segment
  rw [List.ofFn_add]
  simp [Nat.add_assoc]

private theorem segment_blocks {α : Type} (f : ℕ → α) (k m n : ℕ) (block : List α)
    (h : ∀ i < m, segment f (k + i * n) n = block) :
    segment f k (m * n) = (List.replicate m block).flatten := by
  unfold segment
  rw [List.ofFn_mul, ← List.ofFn_const]
  congr 2
  funext i
  simpa [segment, Nat.add_assoc] using h i.val i.isLt

/-- The indexed colors give exactly the item word of the paper. -/
theorem item_word (a : ℕ) :
    (List.ofFn fun p : Fin (4 * a + 17) => itemColor a (p.val + 1)) =
      [1] ++ (List.replicate 4 [neutral, 1]).flatten ++
      (List.replicate a [neutral, 0, neutral, 1]).flatten ++
      (List.replicate 4 [neutral, 1]).flatten := by
  have head : segment (itemColor a) 1 1 = [1] := by simp [segment, List.ofFn_succ, itemColor]
  have pre : segment (itemColor a) 2 (4 * 2) = (List.replicate 4 [neutral, 1]).flatten := by
    apply segment_blocks
    intro i hi
    simp [segment, List.ofFn_succ, itemColor]
    split_ifs <;> first | decide | omega
  have body : segment (itemColor a) 10 (a * 4) =
      (List.replicate a [neutral, 0, neutral, 1]).flatten := by
    apply segment_blocks
    intro i hi
    simp [segment, List.ofFn_succ, itemColor]
    split_ifs <;> first | omega | (simp [neutral]; omega)
  have post : segment (itemColor a) (10 + a * 4) (4 * 2) =
      (List.replicate 4 [neutral, 1]).flatten := by
    apply segment_blocks
    intro i hi
    simp [segment, List.ofFn_succ, itemColor]
    split_ifs <;> first | omega | (simp [neutral]; omega)
  rw [show 4 * a + 17 = 1 + 4 * 2 + a * 4 + 4 * 2 by omega]
  rw [show (List.ofFn fun p : Fin (1 + 4 * 2 + a * 4 + 4 * 2) => itemColor a (p.val + 1)) =
      segment (itemColor a) 1 (1 + 4 * 2 + a * 4 + 4 * 2) by
    unfold segment
    congr 1
    funext p
    rw [Nat.add_comm]]
  rw [segment_add, segment_add, segment_add, head, pre, body,
    show 1 + (1 + 4 * 2 + a * 4) = 10 + a * 4 by omega, post]

theorem clock_bin_word (B j : ℕ) :
    (List.ofFn fun r : Fin (2 * B + 1) => clockSlot B (j * clockPeriod B + r.val)) =
      (List.replicate B [{0}, {1}]).flatten ++ [{0}] := by
  have body : segment (fun r => clockSlot B (j * clockPeriod B + r)) 0 (B * 2) =
      (List.replicate B [{0}, {1}]).flatten := by
    apply segment_blocks
    intro i hi
    simp [segment, List.ofFn_succ]
    rw [clockSlot_bin _ _ _ (by omega), clockSlot_bin _ _ _ (by omega)]
    split_ifs <;> first | decide | omega
  rw [Nat.mul_comm 2 B]
  have he := segment_add (fun r => clockSlot B (j * clockPeriod B + r)) 0 (B * 2) 1
  rw [body] at he
  simpa [segment, List.ofFn_succ, Nat.mul_comm B 2,
    clockSlot_bin B j (2 * B) le_rfl] using he

theorem card_separators {I : Instance} (h : Valid3P I) :
    (Finset.univ.filter fun p : Fin (clockSteps I) =>
      p.val % clockPeriod I.B = 2 * I.B + 1).card = I.m - 1 := by
  let r := 2 * I.B + 1
  have hr : r < clockPeriod I.B := by unfold clockPeriod; omega
  have hq : 0 < clockPeriod I.B := by omega
  have inRange (j : ℕ) : j * clockPeriod I.B + r < clockSteps I ↔ j < I.m - 1 := by
    rw [clockSlot_in_range h _ _ hr]
    unfold r
    omega
  symm
  rw [← Finset.card_range (I.m - 1)]
  refine Finset.card_bij
    (fun j hj => (⟨j * clockPeriod I.B + r, (inRange j).mpr (Finset.mem_range.mp hj)⟩ :
        Fin (clockSteps I))) ?_ ?_ ?_
  · intro j _
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hr]⟩
  · intro j _ k _ he
    exact Nat.mul_right_cancel hq (Nat.add_right_cancel (congrArg Fin.val he))
  · intro p hp
    have he : (p.val / clockPeriod I.B) * clockPeriod I.B + r = p.val := by
      rw [Nat.add_comm, ← show p.val % clockPeriod I.B = r from (Finset.mem_filter.mp hp).2,
        Nat.mod_add_div']
    exact ⟨_, Finset.mem_range.mpr ((inRange _).mp (he.symm ▸ p.isLt)), Fin.ext he⟩

theorem card_steps {I : Instance} (h : Valid3P I) :
    Fintype.card (Step I) = 6 * I.m * I.B + 53 * I.m - 1 := by
  have hc := clockSteps_succ h
  unfold clockPeriod at hc
  rw [Nat.mul_add, Nat.mul_left_comm, Nat.mul_comm I.m 2] at hc
  rw [Fintype.card_sigma, Fintype.sum_option]
  simp only [Fintype.card_fin]
  simp only [steps, Item, Fintype.card_fin, Finset.sum_add_distrib, ← Finset.mul_sum,
    h.2.2.2, Finset.sum_const, Finset.card_univ, smul_eq_mul, Nat.mul_assoc 6,
    Nat.mul_comm (3 * I.m) 17]
  omega

/-- Count both edges of each separator. -/
theorem card_edges {I : Instance} (h : Valid3P I) :
    ∑ c : Color, Fintype.card (Edge I c) = 6 * I.m * I.B + 54 * I.m - 2 := by
  have hslot (p : Fin (clockSteps I)) : (clockSlot I.B p.val).card =
      1 + if p.val % clockPeriod I.B = 2 * I.B + 1 then 1 else 0 := by
    unfold clockSlot
    split
    · exact Finset.card_pair (by decide)
    · simp
  have hedges : ∑ c : Color, Fintype.card (Edge I c) =
      ∑ e : Step I, (stepColors e).card := by
    simp only [Edge, Fintype.card_subtype, Finset.card_filter]
    rw [Finset.sum_comm]
    simp
  rw [hedges, Fintype.sum_sigma, Fintype.sum_option]
  change (∑ p : Fin (clockSteps I), (clockSlot I.B p.val).card) +
    (∑ i : Item I, ∑ _p : Fin (4 * I.a i + 17), ({itemColor (I.a i) (_p.val + 1)} : Finset Color).card) = _
  simp only [Finset.card_singleton, hslot, Finset.sum_add_distrib, ← Finset.mul_sum,
    h.2.2.2,
    ← Finset.card_filter, card_separators h, Finset.sum_const, smul_eq_mul, Nat.mul_one,
    Finset.card_univ, Fintype.card_fin]
  have hc := card_steps h
  rw [Fintype.card_sigma, Fintype.sum_option] at hc
  simp only [Fintype.card_fin] at hc
  simp only [steps, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, Finset.card_univ,
    Item, Fintype.card_fin, ← Finset.mul_sum, h.2.2.2] at hc
  have hm := h.1
  omega

end TTOrder
