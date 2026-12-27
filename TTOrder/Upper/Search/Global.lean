module

public import TTOrder.Upper.Small

/-! Combining all components leaves the same row bound, evaluated at
the total number of physical axes. -/

@[expose] public section
namespace TTOrder.Search

open Finset

theorem table_mono {u v : ℕ} (e : ℕ) (h : u ≤ v) :
    tableBound u e ≤ tableBound v e :=
  Nat.add_le_add_left (Nat.mul_le_mul h (Nat.add_le_add_left
    (Nat.mul_le_mul (Nat.pow_le_pow_left (Nat.succ_le_succ h) e) h) _)) _

theorem row_mono {u v : ℕ} (h : u ≤ v) : rowBound u ≤ rowBound v :=
  Nat.add_le_add (table_mono _ h) (Nat.mul_le_mul (by omega) (table_mono _ h))

theorem table_add (e : ℕ) {u v : ℕ} (hu : 0 < u) (hv : 0 < v) :
    tableBound u e + tableBound v e ≤ tableBound (u+v) e := by
  let p := (u+v+1)^e
  have h₁ : (u+1)^e ≤ p := Nat.pow_le_pow_left (by omega) e
  have h₂ : (v+1)^e ≤ p := Nat.pow_le_pow_left (by omega) e
  have h₃ : 1 ≤ u * (p * v) := Nat.mul_pos hu
    (Nat.mul_pos (pow_pos (Nat.succ_pos _) _) hv)
  have h₄ := Nat.mul_le_mul_left u (Nat.mul_le_mul_right u h₁)
  have h₅ := Nat.mul_le_mul_left v (Nat.mul_le_mul_right v h₂)
  change tableBound u e + tableBound v e ≤ 1 + (u + v) * (1 + p * (u + v))
  simp only [tableBound, Nat.add_mul, Nat.mul_add, Nat.mul_one]
  omega

theorem row_add {u v : ℕ} (hu : 0 < u) (hv : 0 < v) :
    rowBound u + rowBound v ≤ rowBound (u+v) := by
  unfold rowBound
  rw [add_add_add_comm]
  refine Nat.add_le_add (table_add _ hu hv) ?_
  apply le_trans (Nat.add_le_add (Nat.mul_le_mul_left (4*u-6) (table_mono 180
    (Nat.le_add_right u v))) (Nat.mul_le_mul_left (4*v-6) (table_mono 180 (Nat.le_add_left v u))))
  rw [← Nat.add_mul]
  exact Nat.mul_le_mul_right _ (by omega)

variable {I K : Type} [Fintype I] [DecidableEq I] [Field K] {n : I → ℕ}

omit [Fintype I] in
theorem sum_rows_le (S : Finset (Finset I)) (h : ∀ B ∈ S, B.Nonempty) :
    ∑ B ∈ S, rowBound B.card ≤ rowBound (∑ B ∈ S, B.card) := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert B S hb ih =>
    rw [sum_insert hb,sum_insert hb]
    rcases S.eq_empty_or_nonempty with rfl|hn
    · simp
    have h₁ : ∀ X ∈ S, X.Nonempty := fun _ hx => h _ (mem_insert_of_mem hx)
    have h₂ : 0 < ∑ X ∈ S, X.card := sum_pos (fun _ hx => card_pos.mpr (h₁ _ hx)) hn
    exact (Nat.add_le_add_left (ih h₁) _).trans
      (row_add (card_pos.mpr (h _ (mem_insert_self ..))) h₂)

theorem component_rows [Infinite K] (T : Tensor K n) :
    ∑ C ∈ components T, rowBound C.card ≤ rowBound (Fintype.card I) := by
  have he : ∑ C ∈ components T, C.card = Fintype.card I := by
    calc
      _ = ((components T).biUnion id).card := by
        symm
        apply card_biUnion
        intro C hc D hd hne
        exact components_disjoint (T := T) (C := C) (D := D) hc hd hne
      _ = _ := by rw [components_cover,card_univ]
  exact (sum_rows_le _ (fun _ hc => component_nonempty hc)).trans_eq (congrArg rowBound he)

theorem forest_rows [Infinite K] {T : Tensor K n} (x : Coord n) (a : Forest I)
    (h : ∀ C ∈ components T, Certified (factorOn T x C) (a C)) :
    ∃ m : (C : Finset I) → Memo ↥C,
    (∀ C ∈ components T, Built (factorOn T x C) (m C) (a C)) ∧
    ∑ C ∈ components T, rows (factorOn T x C) (m C) (a C) ≤ rowBound (Fintype.card I) := by
  classical
  have aux (C : Finset I) : ∃ m : Memo ↥C, C ∈ components T →
      Built (factorOn T x C) m (a C) ∧ rows (factorOn T x C) m (a C) ≤ rowBound C.card := by
    by_cases hc : C ∈ components T
    · obtain ⟨m,hm,hr,_⟩ := h C hc
      exact ⟨m,fun _ => ⟨hm,by simpa only [Fintype.card_coe] using hr⟩⟩
    exact ⟨fun _ => ⟨∅,∅,fun _ => stop _⟩,fun he => (hc he).elim⟩
  choose m hm using aux
  exact ⟨m,fun C hc => (hm C hc).1,
    (sum_le_sum fun C hc => (hm C hc).2).trans (component_rows T)⟩

end TTOrder.Search
