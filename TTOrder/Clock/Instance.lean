module

public import TTOrder.Basic

/-! Unary input for the construction in §8. One bit terminates each run,
including the last run. An item is identified by its position in the list. -/

@[expose] public section
namespace TTOrder

structure Instance where
  m : ℕ
  B : ℕ
  a : Fin (3 * m) → ℕ

abbrev Item (I : Instance) := Fin (3 * I.m)
abbrev Bin (I : Instance) := Fin I.m

def Valid3P (I : Instance) : Prop :=
  0 < I.m ∧ 0 < I.B ∧
  (∀ i, 0 < I.a i ∧ I.B < 4 * I.a i ∧ 2 * I.a i < I.B) ∧
  (∑ i, I.a i) = I.m * I.B

instance (I : Instance) : Decidable (Valid3P I) := by
  unfold Valid3P
  infer_instance

theorem Valid3P.three_le_B {I : Instance} (h : Valid3P I) : 3 ≤ I.B := by
  have hm := h.1
  obtain ⟨ha, _, hb⟩ := h.2.2.1 ⟨0, by omega⟩
  omega

/-- IDs with equal weights can be assigned to different bins. -/
def Packing (I : Instance) (b : Item I → Bin I) : Prop :=
  ∀ j, (∑ i, if b i = j then I.a i else 0) = I.B

/-- The size bounds force every bin to be a triple. -/
theorem Packing.card_fiber {I : Instance} {b : Item I → Bin I}
    (hp : Packing I b) (h : Valid3P I) (j : Bin I) :
    (Finset.univ.filter fun i => b i = j).card = 3 := by
  let s := Finset.univ.filter fun i => b i = j
  have hs : ∑ i ∈ s, I.a i = I.B := by rw [Finset.sum_filter]; exact hp j
  have hn : s.Nonempty := by
    by_contra he
    rw [Finset.not_nonempty_iff_eq_empty.mp he, Finset.sum_empty] at hs
    exact (Nat.ne_of_gt h.2.1) hs.symm
  have h₁ := Finset.sum_lt_sum_of_nonempty hn (fun i _ => (h.2.2.1 i).2.1)
  have h₂ := Finset.sum_lt_sum_of_nonempty hn (fun i _ => (h.2.2.1 i).2.2)
  rw [Finset.sum_const, smul_eq_mul, ← Finset.mul_sum, hs] at h₁
  rw [Finset.sum_const, smul_eq_mul, ← Finset.mul_sum, hs] at h₂
  change s.card = 3
  have := Nat.lt_of_mul_lt_mul_right h₁
  have := Nat.lt_of_mul_lt_mul_right h₂
  omega

/-- The fixed no instance used for invalid inputs. -/
def fixedNo : Instance := ⟨2, 15, fun i => if i.val < 3 then 4 else 6⟩

theorem fixedNo_valid : Valid3P fixedNo := by
  decide

theorem fixedNo_impossible : ¬ ∃ b, Packing fixedNo b := by
  rintro ⟨b, hb⟩
  have hd : 2 ∣ fixedNo.B := by
    rw [← hb ⟨0, by decide⟩]
    refine Finset.dvd_sum fun i _ => ?_
    split
    · change 2 ∣ if i.val < 3 then (4 : ℕ) else 6
      split <;> decide
    · exact dvd_zero _
  exact (by decide : ¬ (2 : ℕ) ∣ 15) hd

namespace Unary

def fields : List ℕ → List Bool
  | [] => []
  | a :: as => List.replicate a true ++ false :: fields as

def readFields : List Bool → Option (List ℕ)
  | [] => some []
  | false :: xs => (readFields xs).map (0 :: ·)
  | true :: xs =>
    match readFields xs with
    | some (a :: as) => some ((a + 1) :: as)
    | _ => none

@[simp] theorem readFields_fields (ns : List ℕ) : readFields (fields ns) = some ns := by
  induction ns with
  | nil => rfl
  | cons a as ih =>
    rw [fields]
    induction a with
    | zero => simp [readFields, ih]
    | succ a ha => simp [List.replicate_succ, readFields, ha]

theorem length_fields (ns : List ℕ) : (fields ns).length = ns.sum + ns.length := by
  induction ns with
  | nil => rfl
  | cons a as ih => simp only [fields, List.length_append, List.length_replicate,
      List.length_cons, List.sum_cons, ih]; omega

/-- Encode the target and all weights in order. The item count determines m. -/
def encode (I : Instance) := fields (I.B :: List.ofFn I.a)

theorem length_encode {I : Instance} (h : Valid3P I) :
    (encode I).length = I.B + I.m * I.B + (3 * I.m + 1) := by
  simp [encode, length_fields, List.sum_ofFn, h.2.2.2]

def assemble (B : ℕ) (xs : List ℕ) (m : ℕ) : Option Instance :=
  if h : 3 * m = xs.length then
    some ⟨m, B, fun i => xs.get (Fin.cast h i)⟩
  else none

@[simp] theorem assemble_ofFn (I : Instance) :
    assemble I.B (List.ofFn I.a) I.m = some I := by
  unfold assemble
  rw [dite_eq_left (List.length_ofFn.symm)]
  congr
  funext i
  simp

def parse (s : List Bool) : Option Instance :=
  match readFields s with
  | some (B :: xs) => assemble B xs (xs.length / 3)
  | _ => none

@[simp] theorem parse_encode (I : Instance) : parse (encode I) = some I := by
  simp [parse, encode, assemble_ofFn]

/-- A round-trip check excludes every noncanonical string. -/
def decode (s : List Bool) : Option {I : Instance // Valid3P I} := do
  let I ← parse s
  if h : Valid3P I ∧ encode I = s then return ⟨I, h.1⟩ else none

theorem decode_iff (s : List Bool) (I : {I : Instance // Valid3P I}) :
    decode s = some I ↔ encode I.val = s := by
  constructor
  · unfold decode
    cases hp : parse s with
    | none => simp
    | some J =>
      simp only [Option.bind_eq_bind, Option.bind_some]
      split
      · rename_i h
        rintro he
        cases he
        exact h.2
      · simp
  · rintro rfl
    simp [decode, I.property]

def total (s : List Bool) : {I : Instance // Valid3P I} :=
  (decode s).getD ⟨fixedNo, fixedNo_valid⟩

theorem total_encode {I : Instance} (h : Valid3P I) : (total (encode I)).val = I := by
  rw [total, (decode_iff _ ⟨I, h⟩).mpr rfl]
  rfl

theorem total_invalid {s : List Bool}
    (h : ¬ ∃ I, Valid3P I ∧ encode I = s) : (total s).val = fixedNo := by
  unfold total
  cases hd : decode s with
  | none => rfl
  | some I => exact (h ⟨I.val, I.property, (decode_iff _ _).mp hd⟩).elim

end Unary

/-- The total map preserves and reflects the unary language, including malformed inputs. -/
theorem valid_packing (s : List Bool) :
    (∃ b, Packing (Unary.total s).val b) ↔
      ∃ I, Valid3P I ∧ Unary.encode I = s ∧ ∃ b, Packing I b := by
  constructor
  · unfold Unary.total
    cases hd : Unary.decode s with
    | none => exact fun hp => (fixedNo_impossible hp).elim
    | some I => exact fun hp => ⟨I.val, I.property, (Unary.decode_iff _ _).mp hd, hp⟩
  · rintro ⟨I, h, rfl, hp⟩
    rw [Unary.total_encode h]
    exact hp

end TTOrder
