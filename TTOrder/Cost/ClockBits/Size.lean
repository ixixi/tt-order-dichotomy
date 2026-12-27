module

public import TTOrder.Cost.Deterministic
public import TTOrder.Cost.Encoding.Bounds

/-! Upper bounds for the length of the explicit representation, including
every header field and every coefficient of every core. -/

@[expose] public section
namespace TTOrder.Encoding

private theorem bits_size (n : ℕ) : n.bits.length ≤ n := by
  induction n using Nat.binaryRec with
  | zero => exact le_rfl
  | bit b n ih =>
    by_cases h : n = 0 → b = true
    · rw [Nat.bits_append_bit n b h, List.length_cons]
      cases b <;> simp [Nat.bit] at h ⊢ <;> omega
    push Not at h
    obtain ⟨rfl,_⟩ := h
    cases b <;> decide

theorem natCode_length_le (n : ℕ) : (natCode n).length ≤ 2*n + 3 := by
  rw [natCode_length]
  have := bits_size (n+1)
  omega

theorem flatMap_length_le {α : Type} {f : α → Bits} {l : List α} {M : ℕ}
    (h : ∀ x ∈ l, (f x).length ≤ M) :
    (l.flatMap f).length ≤ l.length * M := by
  induction l with
  | nil => simp
  | cons x l ih =>
    rw [List.flatMap_cons, List.length_append, List.length_cons, Nat.succ_mul, Nat.add_comm _ M]
    exact Nat.add_le_add (h x List.mem_cons_self) (ih fun a ha => h a (List.mem_cons_of_mem _ ha))

variable {I K : Type} {n : I → ℕ} {w : List I} {D W M : ℕ}

theorem header_length_le (C : Train K n w 1)
    (hd : ∀ i ∈ w, n i ≤ D) (hw : C.Bounded W) :
    (header C).length ≤ w.length * (2*D + 2*W + 8) + 3 := by
  have dims : ((w.map n).flatMap natCode).length ≤ (w.map n).length * (2*D + 3) := by
    apply flatMap_length_le
    intro a ha
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ha
    have := hd i hi
    exact (natCode_length_le _).trans (by omega)
  rw [List.length_map] at dims
  have ws : ((rights C).dropLast.flatMap natCode).length ≤ w.length * (2*W + 3) := by
    refine le_trans (flatMap_length_le ?_) (Nat.mul_le_mul_right _ ?_)
    · intro a ha
      obtain ⟨j,hj,he⟩ := List.mem_iff_getElem.mp (List.mem_of_mem_dropLast ha)
      have hj' : j < w.length := by rwa [rights_length] at hj
      have eq := rights_get C hj'
      rw [List.getElem?_eq_getElem hj,he,Option.some.injEq] at eq
      rw [eq]
      have := (hw (j+1) hj').2
      exact (natCode_length_le _).trans (by omega)
    · rw [List.length_dropLast,rights_length]
      omega
  rw [header,List.length_append,List.length_append]
  refine (Nat.add_le_add (Nat.add_le_add (natCode_length_le _) dims) ws).trans ?_
  rw [Nat.mul_add, Nat.mul_add, Nat.mul_add, Nat.mul_add]
  omega

theorem slot_count_le (C : Train K n w 1)
    (hd : ∀ i ∈ w, n i ≤ D) (hw : C.Bounded W) :
    (coefficients C).length ≤ w.length * (D*W*W) := by
  rw [slot_count]
  have hl := Finset.sum_le_card_nsmul Finset.univ
    (fun i : Fin w.length => n w[i] * C.bond i * C.bond (i.val + 1))
    (D*W*W) (fun i _ => Nat.mul_le_mul
      (Nat.mul_le_mul (hd _ (List.getElem_mem i.isLt)) (hw _ i.isLt.le).2) (hw _ i.isLt).2)
  simpa only [Finset.card_univ,Fintype.card_fin,smul_eq_mul] using hl

/-- A bound for any explicitly supplied train with bounded dimensions,
bonds and coefficient word lengths. -/
theorem encode_length_le (c : Code K) (C : Train K n w 1)
    (hd : ∀ i ∈ w, n i ≤ D) (hw : C.Bounded W)
    (hc : ∀ a ∈ coefficients C, (c.put a).length ≤ M) :
    (encode c C).length ≤ w.length * (2*D + 2*W + 8 + D*W*W*M) + 3 := by
  rw [encode,List.length_append]
  have h := (flatMap_length_le hc).trans (Nat.mul_le_mul_right _ (slot_count_le C hd hw))
  refine (Nat.add_le_add (header_length_le C hd hw) h).trans ?_
  rw [Nat.mul_add w.length (_ + 8), Nat.mul_assoc w.length, Nat.add_right_comm]

variable [Field K]

theorem coefficients_binary {p : ℕ} {C : Train K n w p} (h : C.Deterministic) :
    ∀ a ∈ coefficients C, a = 0 ∨ a = 1 := by
  induction C with
  | nil => simp [coefficients]
  | cons G C ih =>
    intro a ha
    rw [coefficients,List.mem_append] at ha
    rcases ha with hg | hc
    · obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hg
      exact (h.1 _ _).1 _
    exact ih h.2 a hc

def binarySize (c : Code K) : ℕ := max (c.put 0).length (c.put 1).length

theorem deterministic_length_le (c : Code K) (C : Train K n w 1)
    (hd : ∀ i ∈ w, n i ≤ D) (hw : C.Bounded W) (hc : C.Deterministic) :
    (encode c C).length ≤ w.length * (2*D + 2*W + 8 + D*W*W*binarySize c) + 3 := by
  apply encode_length_le _ _ hd hw
  intro a ha
  rcases coefficients_binary hc a ha with rfl | rfl
  · exact le_max_left _ _
  · exact le_max_right _ _

end TTOrder.Encoding
