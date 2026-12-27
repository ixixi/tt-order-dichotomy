module

public import TTOrder.Cost.Encoding.Train

/-! Bounds from explicit listing, including redundant states of the
actual input. Every entry takes at least one bit. No bound on the
dimensions is imposed by the integer encoding itself. -/

@[expose] public section
namespace TTOrder.Encoding

variable {I K : Type} {n : I → ℕ} {w : List I} {p d : ℕ}

theorem word_count {f : K → Bits} (hf : ∀ a, 0 < (f a).length) (l : List K) :
    l.length ≤ (l.flatMap f).length := by
  induction l with
  | nil => exact le_rfl
  | cons a l ih =>
    rw [List.length_cons,List.flatMap_cons,List.length_append]
    have := hf a
    omega

theorem word_bound (f : K → Bits) {l : List K} {x : K} (hx : x ∈ l) :
    (f x).length ≤ (l.flatMap f).length := by
  induction l with
  | nil => contradiction
  | cons a l ih =>
    rw [List.flatMap_cons,List.length_append]
    rcases List.mem_cons.mp hx with rfl | h
    · exact Nat.le_add_right _ _
    exact (ih h).trans (Nat.le_add_left _ _)

theorem slot_count (C : Train K n w p) :
    (coefficients C).length =
      ∑ i : Fin w.length, n w[i] * C.bond i * C.bond (i.val + 1) := by
  induction C with
  | nil => simp [coefficients]
  | cons G C ih =>
    rw [coefficients,List.length_append,entries_length,ih]
    erw [Fin.sum_univ_succ]
    simp [Train.bond]

theorem shape (C : Train K n w p) (hn : ∀ i ∈ w, 0 < n i)
    (hb : ∀ t ≤ w.length, 0 < C.bond t) :
    w.length ≤ (coefficients C).length ∧
    (∀ i ∈ w, n i ≤ (coefficients C).length) ∧
    (∀ t ≤ w.length, C.bond t ≤ max 1 (coefficients C).length) := by
  induction C with
  | nil => simp [coefficients,Train.bond]
  | @cons i v s t G C ih =>
    have hs : 0 < s := by simpa [Train.bond] using hb 0 (by simp)
    have hb' (j) (hj : j ≤ v.length) : 0 < C.bond j :=
      hb (j+1) (Nat.succ_le_succ hj)
    have ht : 0 < t := by simpa [Train.bond] using hb' 0 (by simp)
    have hi := hn i List.mem_cons_self
    have hm := (Nat.le_mul_of_pos_right (n i) hs).trans (Nat.le_mul_of_pos_right _ ht)
    have hl := (Nat.le_mul_of_pos_left s hi).trans (Nat.le_mul_of_pos_right _ ht)
    obtain ⟨hv,hd,hw⟩ := ih (fun a ha => hn a (List.mem_cons_of_mem _ ha)) hb'
    rw [coefficients,List.length_append,entries_length,List.length_cons]
    refine ⟨by omega,?_,?_⟩
    · intro a ha
      rcases List.mem_cons.mp ha with rfl | ha
      · exact hm.trans (Nat.le_add_right _ _)
      exact (hd a ha).trans (Nat.le_add_left _ _)
    · rintro (_ | j) hj
      · rw [Train.bond]
        omega
      rw [Train.bond]
      exact (hw j (Nat.succ_le_succ_iff.mp hj)).trans (max_le_max_left _ (Nat.le_add_left _ _))

theorem entries_le_bits (c : Code K) (C : Train K n w 1) :
    (coefficients C).length ≤ (encode c C).length := by
  rw [encode,List.length_append]
  exact (word_count c.pos _).trans (Nat.le_add_left _ _)

theorem coefficient_bits (c : Code K) (C : Train K n w 1) {x : K} (h : x ∈ coefficients C) :
    (c.put x).length ≤ (encode c C).length := by
  rw [encode,List.length_append]
  exact (word_bound c.put h).trans (Nat.le_add_left _ _)

theorem header_pos (C : Train K n w p) : 0 < (header C).length := by
  unfold header
  rw [List.length_append,List.length_append]
  have := natCode_pos w.length
  omega

theorem width_le_bits (c : Code K) (C : Train K n w 1)
    (hn : ∀ i ∈ w, 0 < n i) (hb : ∀ t ≤ w.length, 0 < C.bond t) :
    width C ≤ (encode c C).length := by
  have hm : max 1 (coefficients C).length ≤ (encode c C).length := by
    refine max_le ?_ (entries_le_bits c C)
    rw [encode,List.length_append]
    exact (header_pos C).trans_le (Nat.le_add_right _ _)
  refine Finset.sup_le fun t ht => ?_
  exact ((shape C hn hb).2.2 _ (Nat.lt_succ_iff.mp (Finset.mem_range.mp ht))).trans hm

/-- Physical input size bounds. They apply in particular to Fin d,
and also directly to trains whose axes have symbolic names. -/
theorem train_bounds [Fintype I] [DecidableEq I] (c : Code K) (C : Train K n w 1)
    (hd : w.Nodup) (ha : w.toFinset = Finset.univ) (hn : ∀ i, 0 < n i)
    (hb : ∀ t ≤ w.length, 0 < C.bond t) :
    let N := (encode c C).length
    Fintype.card I ≤ N ∧ (∀ i, n i ≤ N) ∧ width C ≤ N ∧
      C.Bounded N ∧ (∀ x ∈ coefficients C, (c.put x).length ≤ N) := by
  have dim := List.toFinset_card_of_nodup hd
  rw [ha,Finset.card_univ] at dim
  have hw := width_le_bits c C (fun i _ => hn i) hb
  have hs := shape C (fun i _ => hn i) hb
  have hlen := entries_le_bits c C
  refine ⟨dim.trans_le (hs.1.trans hlen),fun i => ?_,hw,
    fun t ht => ⟨hb t ht,(bond_le_width C ht).trans hw⟩,fun _ hx => coefficient_bits c C hx⟩
  exact (hs.2.1 i (List.mem_toFinset.mp (ha.symm ▸ Finset.mem_univ _))).trans hlen

theorem input_bounds {n : Fin d → ℕ} {w : List (Fin d)} (c : Code K) (C : Train K n w 1)
    (hd : w.Nodup) (ha : w.toFinset = Finset.univ) (hn : ∀ i, 0 < n i)
    (hb : ∀ t ≤ w.length, 0 < C.bond t) :
    let N := (encode c C).length
    d ≤ N ∧ (∀ i, n i ≤ N) ∧ width C ≤ N ∧
      C.Bounded N ∧ (∀ x ∈ coefficients C, (c.put x).length ≤ N) := by
  simpa only [Fintype.card_fin] using train_bounds c C hd ha hn hb

end TTOrder.Encoding
