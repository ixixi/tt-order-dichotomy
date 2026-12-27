module

public import TTOrder.Cuts

/-! Walks in intervals of cuts. Artificial endpoints must pass the same
test as interior cuts. The two full-problem endpoints are automatic at positive width. -/

@[expose] public section
namespace TTOrder

variable {I K : Type} [DecidableEq I] {n : I → ℕ}
variable {r : Finset I → ℕ} {b : ℕ} {J S Y : Finset I} {u v w : List I}

/-- The cut after reading the first t axes from J. -/
def cutAt (J : Finset I) (w : List I) (t : ℕ) := J ∪ (w.take t).toFinset

def Walk (r : Finset I → ℕ) (b : ℕ) (J S : Finset I) (w : List I) : Prop :=
  J ⊆ S ∧ w.Nodup ∧ w.toFinset = S \ J ∧ ∀ t ≤ w.length, r (cutAt J w t) ≤ b

def Reach (r : Finset I → ℕ) (b : ℕ) (J S : Finset I) := ∃ w, Walk r b J S w

theorem prefix_mono {a c : ℕ} (h : a ≤ c) : cutAt J w a ⊆ cutAt J w c := by
  intro i hi
  simp only [cutAt, Finset.mem_union, List.mem_toFinset] at hi ⊢
  refine hi.imp_right fun hx => (List.take_sublist a (w.take c)).subset ?_
  rwa [List.take_take, Nat.min_eq_left h]

theorem prefix_succ {t : ℕ} (h : t < w.length) :
    cutAt J w (t+1) = insert w[t] (cutAt J w t) := by
  ext i
  unfold cutAt
  rw [List.take_succ_eq_append_getElem h]
  simp only [Finset.mem_union, List.mem_toFinset, List.mem_append, List.mem_singleton, Finset.mem_insert]
  tauto

theorem Walk.last (h : Walk r b J S w) : cutAt J w w.length = S := by
  simp [cutAt, h.2.2.1, Finset.union_sdiff_of_subset h.1]

theorem Walk.inside (h : Walk r b J S w) {t : ℕ} (ht : t ≤ w.length) :
    J ⊆ cutAt J w t ∧ cutAt J w t ⊆ S :=
  ⟨Finset.subset_union_left, (prefix_mono ht).trans h.last.le⟩

theorem Walk.mem (h : Walk r b J S w) (i : I) :
    i ∈ w ↔ i ∈ S ∧ i ∉ J := by
  rw [← List.mem_toFinset, h.2.2.1, Finset.mem_sdiff]

theorem walk_append (hu : Walk r b J Y u) (hv : Walk r b Y S v) :
    Walk r b J S (u ++ v) := by
  refine ⟨hu.1.trans hv.1, List.nodup_append.mpr ⟨hu.2.1, hv.2.1, ?_⟩, ?_, ?_⟩
  · rintro i hi j hj rfl
    exact ((hv.mem _).mp hj).2 ((hu.mem _).mp hi).1
  · ext i
    simp only [List.mem_toFinset, List.mem_append, hu.mem, hv.mem, Finset.mem_sdiff]
    by_cases h : i ∈ Y
    · simp [h, hv.1 h]
    · simp [h, mt (@hu.1 i) h]
  · intro t ht
    by_cases h : t ≤ u.length
    · simpa only [cutAt, List.take_append_of_le_length h] using hu.2.2.2 t h
    · rw [List.length_append] at ht
      have hlast : J ∪ u.toFinset = Y := by simpa [cutAt] using hu.last
      simpa only [cutAt, List.take_append, List.take_of_length_le (by omega : u.length ≤ t),
        List.toFinset_append, ← Finset.union_assoc, hlast] using hv.2.2.2 (t - u.length) (by omega)

/-- Split a path without dropping the test at the common cut. -/
theorem walk_split (h : Walk r b J S (u ++ v)) :
    Walk r b J (J ∪ u.toFinset) u ∧ Walk r b (J ∪ u.toFinset) S v := by
  have hn := List.nodup_append.mp h.2.1
  have h1 : ∀ i ∈ u, i ∈ S ∧ i ∉ J := fun i hi => (h.mem i).mp (List.mem_append_left _ hi)
  have h2 : ∀ i ∈ v, i ∈ S ∧ i ∉ J := fun i hi => (h.mem i).mp (List.mem_append_right _ hi)
  refine ⟨⟨Finset.subset_union_left, hn.1, ?_, ?_⟩, ⟨?_, hn.2.1, ?_, ?_⟩⟩
  · ext i
    simp only [Finset.mem_sdiff, Finset.mem_union, List.mem_toFinset]
    exact ⟨fun hu => ⟨.inr hu, (h1 i hu).2⟩, fun ⟨he, hne⟩ => he.resolve_left hne⟩
  · intro t ht
    have ha := h.2.2.2 t (by simp; omega)
    simpa only [cutAt, List.take_append_of_le_length ht] using ha
  · exact Finset.union_subset h.1 (fun i hi => (h1 i (List.mem_toFinset.mp hi)).1)
  · ext i
    simp only [Finset.mem_sdiff, Finset.mem_union, List.mem_toFinset]
    constructor
    · intro hi
      exact ⟨(h2 i hi).1, fun hu => hu.elim (h2 i hi).2 (fun he => hn.2.2 i he i hi rfl)⟩
    · rintro ⟨hi, hne⟩
      exact (List.mem_append.mp ((h.mem i).mpr ⟨hi, fun e => hne (.inl e)⟩)).resolve_left
        (fun e => hne (.inr e))
  · intro t ht
    have ha := h.2.2.2 (u.length + t) (by simpa)
    simpa only [cutAt, List.take_append, List.take_of_length_le (Nat.le_add_right u.length t),
      Nat.add_sub_cancel_left, List.toFinset_append, Finset.union_assoc] using ha

omit [DecidableEq I] in
/-- Any prefix of a filtered word comes from a prefix of the original word. -/
theorem prefix_filter_orig (p : I → Bool) {t : ℕ} (ht : t ≤ (w.filter p).length) :
    ∃ j ≤ w.length, (w.filter p).take t = (w.take j).filter p := by
  induction w generalizing t with
  | nil =>
    exact ⟨0, Nat.le_refl _, by simp⟩
  | cons i w ih =>
    by_cases hp : p i = true
    · cases t with
      | zero => exact ⟨0, Nat.zero_le _, by simp⟩
      | succ t =>
        obtain ⟨j, hj, he⟩ := ih (t := t) (by simpa [hp] using ht)
        exact ⟨j+1, Nat.succ_le_succ hj, by simp [hp, he]⟩
    · obtain ⟨j, hj, he⟩ := ih (t := t) (by simpa [hp] using ht)
      exact ⟨j+1, Nat.succ_le_succ hj, by simp [hp, he]⟩

/-- Delete axes above a smaller target when intersection cannot increase rank. -/
theorem walk_project (h : Walk r b J S w) (hj : J ⊆ Y) (hy : Y ⊆ S)
    (hr : ∀ P, J ⊆ P → P ⊆ S → r (P ∩ Y) ≤ r P) :
    Walk r b J Y (w.filter (· ∈ Y)) := by
  refine ⟨hj, List.Nodup.filter _ h.2.1, ?_, ?_⟩
  · ext i
    simp only [List.mem_toFinset, List.mem_filter, h.mem, decide_eq_true_eq, Finset.mem_sdiff]
    exact ⟨fun ⟨⟨_, hn⟩, hi⟩ => ⟨hi, hn⟩, fun ⟨hi, hn⟩ => ⟨⟨hy hi, hn⟩, hi⟩⟩
  · intro t ht
    obtain ⟨j, hj', he⟩ := prefix_filter_orig _ ht
    have hi := h.inside hj'
    have eq : cutAt J (w.filter (· ∈ Y)) t = cutAt J w j ∩ Y := by
      ext i
      simp only [cutAt, he, Finset.mem_inter, Finset.mem_union, List.mem_toFinset,
        List.mem_filter, decide_eq_true_eq]
      by_cases e : i ∈ J
      · simp [e, hj e]
      · simp [e]
    rw [eq]
    exact (hr _ hi.1 hi.2).trans (h.2.2.2 j hj')

variable [Fintype I]

theorem walk_reverse (h : Walk r b J S w) (hs : ∀ P, r Pᶜ = r P) :
    Walk r b Sᶜ Jᶜ w.reverse := by
  refine ⟨fun i hi => Finset.mem_compl.mpr (fun he => Finset.mem_compl.mp hi (h.1 he)),
    by simpa using h.2.1, ?_, ?_⟩
  · ext i
    simp [h.mem, and_comm]
  · intro t _
    let j := w.length - t
    have eq : cutAt Sᶜ w.reverse t = (cutAt J w j)ᶜ := by
      have hn : ((w.take j) ++ w.drop j).Nodup := by simpa using h.2.1
      ext i
      simp only [cutAt, List.take_reverse, List.toFinset_reverse, Finset.mem_union,
        List.mem_toFinset, Finset.mem_compl]
      have hd : i ∈ w.take j → i ∉ w.drop j := fun hi => List.disjoint_left.mp hn.disjoint hi
      have hw := h.mem i
      conv at hw => lhs; rw [← List.take_append_drop j w, List.mem_append]
      change i ∉ S ∨ i ∈ w.drop j ↔ _
      have := @h.1 i
      tauto
    rw [eq, hs]
    exact h.2.2.2 j (Nat.sub_le _ _)

variable [Field K]

theorem walk_univ_iff (T : Tensor K n) (hb : 1 ≤ b) :
    Walk (cutRank T) b ∅ Finset.univ w ↔ Fits T b w := by
  constructor
  · intro h
    exact ⟨h.2.1, by simpa using h.2.2.1,
      fun j _ hj => by simpa [cutAt] using h.2.2.2 j hj.le⟩
  · rintro ⟨hn, hs, ht⟩
    refine ⟨Finset.empty_subset _, hn, by simpa using hs, ?_⟩
    intro t he
    rcases Nat.eq_zero_or_pos t with h | h
    · simpa [cutAt, h] using (cutRank_empty_le_one T).trans hb
    rcases he.eq_or_lt with h' | h'
    · simpa [cutAt, h', hs] using (cutRank_univ_le_one T).trans hb
    simpa [cutAt] using ht t h h'

theorem reach_univ_iff (T : Tensor K n) (hb : 1 ≤ b) :
    Reach (cutRank T) b ∅ Finset.univ ↔ HasOrder T b :=
  exists_congr fun _ => walk_univ_iff T hb

theorem hasOrder_zero (n : I → ℕ) (b : ℕ) : HasOrder (0 : Tensor K n) b :=
  ⟨Finset.univ.toList, Finset.nodup_toList _, Finset.toList_toFinset _,
    fun _ _ _ => (cutRank_zero _).trans_le (Nat.zero_le _)⟩

theorem hasOrder_of_card_le_one (T : Tensor K n) (b : ℕ) (h : Fintype.card I ≤ 1) :
    HasOrder T b := by
  refine ⟨Finset.univ.toList, Finset.nodup_toList _, Finset.toList_toFinset _, ?_⟩
  intro j hj ht
  simp at ht
  omega

end TTOrder
