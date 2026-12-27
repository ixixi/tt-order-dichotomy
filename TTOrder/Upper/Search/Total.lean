module

public import TTOrder.Upper.Search.Stage

/-! One table for each admissible interior, plus the root table. -/

@[expose] public section
namespace TTOrder.Search

open Finset
variable {I K : Type} [Fintype I] [DecidableEq I] [Field K]
  {n : I → ℕ} {T : Tensor K n} {B : Finset I} {m : Memo I} {a : Finset I → Node I}

open scoped Classical in
noncomputable def keys (T : Tensor K n) := univ.filter (Usable T)

theorem mem_keys : B ∈ keys T ↔ Usable T B := by
  classical
  simp [keys]

theorem key_card_lt (h : B ∈ keys T) : B.card < Fintype.card I := by
  obtain ⟨i,hi⟩ := (mem_keys.mp h).1.2.1
  rw [← card_univ]
  exact card_lt_card ⟨subset_univ _,fun hs => mem_compl.mp hi (hs (mem_univ _))⟩

noncomputable def rows (T : Tensor K n) (m : Memo I) (a : Finset I → Node I) :=
  (∑ t ∈ range ((univ : Finset I).card+1), (layer a univ t).card) +
    ∑ B ∈ keys T, entries (m B)

noncomputable def branches (T : Tensor K n) (m : Memo I) (a : Finset I → Node I) :=
  (forks a univ).card + ∑ B ∈ keys T, (forks (m B).plan (m B).rightᶜ).card

def rowBound (d : ℕ) := tableBound d 182 + (4*d-6) * tableBound d 180

def forkBound (d : ℕ) := (d+1)^182 + (4*d-6) * (d+1)^180

theorem keys_bound (T : Tensor K n) : (keys T).card ≤ 4 * Fintype.card I - 6 :=
  strong_count _ fun _ hb => (mem_keys.mp hb).1

variable [Infinite K]

theorem Built.saved (h : Built T m a) (ht : T ≠ 0) (hs : ∀ i j, SameComponent T i j)
    (B : Finset I) (hb : B ∈ keys T) : Saved T B (m B) :=
  h.1.ready ht hs B (key_card_lt hb) (mem_keys.mp hb)

theorem Built.totals (h : Built T m a) (ht : T ≠ 0) (hs : ∀ i j, SameComponent T i j) :
    rows T m a ≤ rowBound (Fintype.card I) ∧
    branches T m a ≤ forkBound (Fintype.card I) := by
  have hroot := (h.sound ht hs).1
  refine ⟨total_entries hroot _ (fun _ hb => (mem_keys.mp hb).1) (h.saved ht hs),
    Nat.add_le_add hroot.2 ?_⟩
  apply (sum_le_sum (s := keys T) (g := fun _ => (Fintype.card I + 1)^180)
    (fun B hb => (h.saved ht hs B hb).2.2)).trans
  rw [sum_const,smul_eq_mul]
  exact Nat.mul_le_mul_right _ (keys_bound T)

def Certified (T : Tensor K n) (a : Finset I → Node I) : Prop :=
  ∃ m, Built T m a ∧ rows T m a ≤ rowBound (Fintype.card I) ∧
    branches T m a ≤ forkBound (Fintype.card I)

theorem certified_exists (ht : T ≠ 0) (hs : ∀ i j, SameComponent T i j) :
    ∃ a, Certified T a := by
  obtain ⟨m,a,h⟩ := root_exists ht hs
  exact ⟨a,m,h,h.totals ht hs⟩

end TTOrder.Search
