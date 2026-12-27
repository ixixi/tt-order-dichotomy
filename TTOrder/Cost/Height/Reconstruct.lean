module

public import TTOrder.Cost.Height.Cramer

/-! Reconstruction over the original field with explicit coefficient
lengths. The bases belong to actual flattenings of the fixed tensor.
No estimate is propagated through a sequence of changes of basis. -/

@[expose] public section
namespace TTOrder.Height

open Encoding

/-- Maximum length of a rational word in the reconstructed train. -/
def coreBits (N b : ℕ) := 4*(b*b + 2*N*b) + 11

variable {I : Type} {n : I → ℕ} {w : List I} {N b D p : ℕ}

theorem listed {m q M : ℕ} {G : Core ℚ m p q}
    (h : ∀ v a c, (rationals.put (G v a c)).length ≤ M) :
    ∀ x ∈ entries G, (rationals.put x).length ≤ M := by
  intro x hx
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hx
  exact h _ _ _

theorem zeros_bound (w : List I) (N b : ℕ) :
    ∀ q ∈ coefficients (Train.zeros (K := ℚ) (n := n) w),
      (rationals.put q).length ≤ coreBits N b := by
  induction w with
  | nil => simp [Train.zeros,coefficients]
  | cons i w ih =>
    intro q h
    rw [Train.zeros,coefficients,List.mem_append] at h
    rcases h with hg|ht
    · apply listed _ q hg
      intro v a c
      change (rationals.put 0).length ≤ _
      have hzero := (Cleared.zero 1 0).word Nat.zero_lt_one (Nat.le_refl (2^0))
      unfold coreBits
      omega
    exact ih _ ht

variable [DecidableEq I] [Fintype I] {J : Finset I} {T : Tensor ℚ n}

private theorem reconstruct (h : T ≠ 0) (hb : 1 ≤ b)
    (hd : 0 < D) (hD : D ≤ 2^N) (hT : ∀ x, Cleared D (2*N) (T x))
    (a : Fin p → Cells n J) (hw : w ≠ [])
    (hwk : Walk (cutRank T) b J Finset.univ w) :
    ∃ C : Train ℚ n w p, (∀ x j, C.run x j 0 = T (fill J (a j) x)) ∧
      (∀ t, 0 < t → t ≤ w.length → C.bond t = cutRank T (cutAt J w t)) ∧
      ∀ q ∈ coefficients C, (rationals.put q).length ≤ coreBits N b := by
  classical
  induction w generalizing J p with
  | nil => contradiction
  | cons i w ih =>
    have eq (t) : cutAt J (i :: w) (t+1) = cutAt (insert i J) w t := by
      simp [cutAt,Finset.insert_union,Finset.union_insert]
    by_cases he : w = []
    · subst w
      have hu : insert i J = Finset.univ := by simpa [cutAt] using hwk.last
      obtain ⟨z,_⟩ := Function.ne_iff.mp h
      let G : Core ℚ (n i) p 1 := fun v => Matrix.of fun j _ =>
        T (fill (insert i J) (addCell i (a j) v) z)
      refine ⟨Train.cons G .nil,?_,?_,?_⟩
      · intro x j
        rw [Train.run,Train.run,Matrix.mul_one]
        change T (fill _ _ _) = _
        rw [← fill_addCell i (a j) x]
        congr 1
        funext k
        have hk : k ∈ insert i J := hu.symm ▸ Finset.mem_univ k
        simp only [fill,dite_eq_left hk]
      · intro t ht hlen
        have ht1 : t = 1 := by simp at hlen; omega
        subst t
        have hu' : cutAt J [i] 1 = Finset.univ := hwk.last
        rw [hu']
        exact le_antisymm (cutRank_pos h _) (cutRank_univ_le_one T)
      rw [coefficients,coefficients,List.append_nil]
      apply listed
      intro v j k
      have hs := (hT (fill (insert i J) (addCell i (a j) v) z)).word hd hD
      exact hs.trans (by
        have := Nat.le_mul_of_pos_right (2*N) hb
        unfold coreBits
        omega)
    obtain ⟨a',c,_,hi,hc⟩ := row_expansion T (insert i J)
    have hh := (walk_split (u := [i]) (v := w) hwk).2
    have hw' : Walk (cutRank T) b (insert i J) Finset.univ w := by simpa using hh
    have hr : cutRank T (insert i J) ≤ b := by
      simpa [cutAt] using hw'.2.2.2 0 (Nat.zero_le _)
    obtain ⟨C,hC,hb',hcoeff⟩ := ih a' he hw'
    let G : Core ℚ (n i) p (cutRank T (insert i J)) :=
      fun v => Matrix.of fun j k => c (addCell i (a j) v) k
    refine ⟨Train.cons G C,?_,?_,?_⟩
    · intro x j
      rw [Train.run,Matrix.mul_apply]
      simp only [hC,G,Matrix.of_apply,hc,fill_addCell]
    · rintro (_ | t) ht hlen
      · omega
      rw [eq,Train.bond]
      cases t with
      | zero => simp [Train.bond,cutAt]
      | succ t => exact hb' _ (Nat.succ_pos _) (Nat.succ_le_succ_iff.mp hlen)
    intro x hx
    rw [coefficients,List.mem_append] at hx
    rcases hx with hg|ht
    · apply listed _ x hg
      intro v j k
      exact (expansion_word hd hT a' hi (addCell i (a j) v) _ (hc _) k).trans
        (Nat.add_le_add_right (Nat.mul_le_mul_left _
          (Nat.add_le_add (Nat.mul_le_mul hr hr) (Nat.mul_le_mul_left _ hr))) _)
    exact hcoeff x ht

/-- All nonzero prefix ranks are attained simultaneously by this train.
When the tensor is zero we use width one throughout. -/
theorem short_train (hb : 1 ≤ b) (hd : 0 < D) (hD : D ≤ 2^N)
    (hT : ∀ x, Cleared D (2*N) (T x)) (hw : w ≠ []) (hf : Fits T b w) :
    ∃ C : Train ℚ n w 1, C.eval = T ∧ C.Bounded b ∧
      (∀ t ≤ w.length, C.bond t = max 1 (cutRank T (w.take t).toFinset)) ∧
      ∀ q ∈ coefficients C, (rationals.put q).length ≤ coreBits N b := by
  by_cases h : T = 0
  · refine ⟨Train.zeros w,(Train.zeros_eval hw).trans h.symm,?_,?_,zeros_bound w N b⟩
    · intro t _
      rw [Train.zeros_bond]
      exact ⟨Nat.zero_lt_one,hb⟩
    intro t _
    rw [Train.zeros_bond,h,cutRank_zero,max_eq_left (Nat.zero_le _)]
  let a : Fin 1 → Cells n ∅ := fun _ i => (Finset.notMem_empty _ i.property).elim
  have hk := (walk_univ_iff T hb).mpr hf
  obtain ⟨C,he,hr,hc⟩ := reconstruct h hb hd hD hT a hw hk
  have hs (t : ℕ) (ht : t ≤ w.length) : C.bond t = cutRank T (w.take t).toFinset := by
    rcases Nat.eq_zero_or_pos t with rfl|hp
    · simp only [Train.bond,List.take_zero,List.toFinset_nil]
      exact le_antisymm (cutRank_pos h _) (cutRank_empty_le_one T)
    simpa [cutAt] using hr t hp ht
  refine ⟨C,?_,?_,?_,hc⟩
  · funext x
    change C.run x 0 0 = _
    rw [he]
    congr 1
  · intro t ht
    rw [hs _ ht]
    exact ⟨cutRank_pos h _,by simpa [cutAt] using hk.2.2.2 t ht⟩
  intro t ht
  rw [hs _ ht,max_eq_right (cutRank_pos h _)]

end TTOrder.Height
