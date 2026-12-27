module

public import TTOrder.Algebra.Open

/-! Counting completed, open and untouched blocks on a path of cuts.
The cut where the completed count first reaches q is a completion step.
It leaves at most five open blocks, even when six were open just before. -/

@[expose] public section
namespace TTOrder

variable {I : Type} [DecidableEq I] {J Y Q B E : Finset I} {w : List I}
  {G : Finset (Finset I)} {q t : ℕ}

namespace Window

def completed (G : Finset (Finset I)) (Q : Finset I) :=
  G.filter (fun B => B ⊆ Q)

def untouched (G : Finset (Finset I)) (Q : Finset I) :=
  G.filter (fun B => Disjoint B Q)

theorem mem_completed : B ∈ completed G Q ↔ B ∈ G ∧ B ⊆ Q := Finset.mem_filter

theorem mem_untouched : B ∈ untouched G Q ↔ B ∈ G ∧ Disjoint B Q := Finset.mem_filter

theorem touched_iff : (B ∩ Q).Nonempty ↔ ¬Disjoint B Q := by
  simp only [Finset.Nonempty,Finset.mem_inter,Finset.not_disjoint_iff]

theorem cover (G : Finset (Finset I)) (Q : Finset I) :
    G ⊆ completed G Q ∪ openBlocks G Q ∪ untouched G Q := by
  intro B hb
  by_cases hd : Disjoint B Q
  · exact Finset.mem_union_right _ (mem_untouched.mpr ⟨hb,hd⟩)
  refine Finset.mem_union_left _ ?_
  by_cases hs : B ⊆ Q
  · exact Finset.mem_union_left _ (mem_completed.mpr ⟨hb,hs⟩)
  exact Finset.mem_union_right _ (mem_openBlocks.mpr ⟨hb,touched_iff.mpr hd,hs⟩)

theorem cover_card (G : Finset (Finset I)) (Q : Finset I) :
    G.card ≤ (completed G Q).card + (openBlocks G Q).card + (untouched G Q).card :=
  (Finset.card_le_card (cover G Q)).trans ((Finset.card_union_le ..).trans
    (Nat.add_le_add_right (Finset.card_union_le ..) _))

/-- A step that completes a tracked block changes no other tracked block. -/
theorem completion {x : I} (hp : ∀ B ∈ G, ∀ E ∈ G, B ≠ E → Disjoint B E)
    (hs : ∀ B ∈ G, 2 ≤ B.card)
    (h : (completed G Q).card < (completed G (insert x Q)).card) :
    (completed G (insert x Q)).card ≤ (completed G Q).card + 1 ∧
    (openBlocks G (insert x Q)).card + 1 ≤ (openBlocks G Q).card := by
  obtain ⟨B,hb,hn⟩ := Finset.not_subset.mp (mt Finset.card_le_card h.not_ge)
  obtain ⟨hb,he⟩ := mem_completed.mp hb
  have hn' : ¬B ⊆ Q := fun e => hn (mem_completed.mpr ⟨hb,e⟩)
  obtain ⟨i,hi,hi'⟩ := Finset.not_subset.mp hn'
  have hx := (Finset.mem_insert.mp (he hi)).resolve_right hi'
  subst i
  have unique (E) (he' : E ∈ G) (hne : E ≠ B) : x ∉ E :=
    Finset.disjoint_right.mp (hp E he' B hb hne) hi
  constructor
  · refine le_trans (Finset.card_le_card ?_) (Finset.card_insert_le B _)
    intro E hE
    obtain ⟨hm,hu⟩ := mem_completed.mp hE
    refine Finset.mem_insert.mpr (or_iff_not_imp_left.mpr fun hne =>
      mem_completed.mpr ⟨hm,?_⟩)
    intro i hi'
    exact (Finset.mem_insert.mp (hu hi')).resolve_left fun e => unique E hm hne (e ▸ hi')
  · have no : B ∉ openBlocks G (insert x Q) := fun e => (mem_openBlocks.mp e).2.2 he
    rw [← Finset.card_insert_of_notMem no]
    apply Finset.card_le_card
    intro E hE
    rcases Finset.mem_insert.mp hE with rfl | hE
    · obtain ⟨i,hi,hne⟩ := Finset.exists_mem_ne (hs E hb) x
      exact mem_openBlocks.mpr ⟨hb,⟨i,Finset.mem_inter.mpr
        ⟨hi,(Finset.mem_insert.mp (he hi)).resolve_left hne⟩⟩,hn'⟩
    obtain ⟨hm,⟨i,hi⟩,hu⟩ := mem_openBlocks.mp hE
    obtain ⟨h₁,h₂⟩ := Finset.mem_inter.mp hi
    have hne : E ≠ B := fun e => no (e ▸ hE)
    exact mem_openBlocks.mpr ⟨hm,⟨i,Finset.mem_inter.mpr
      ⟨h₁,(Finset.mem_insert.mp h₂).resolve_left fun e => unique E hm hne (e ▸ h₁)⟩⟩,
      fun h' => hu (h'.trans (Finset.subset_insert _ _))⟩

theorem untouched_step (hp : ∀ B ∈ G, ∀ E ∈ G, B ≠ E → Disjoint B E) (x : I) (Q : Finset I) :
    (untouched G Q).card ≤ (untouched G (insert x Q)).card + 1 := by
  by_cases h : untouched G Q ⊆ untouched G (insert x Q)
  · exact (Finset.card_le_card h).trans (Nat.le_succ _)
  obtain ⟨B,hb,hn⟩ := Finset.not_subset.mp h
  obtain ⟨hb,hd⟩ := mem_untouched.mp hb
  have hx : x ∈ B := by
    by_contra h
    exact hn (mem_untouched.mpr ⟨hb,Finset.disjoint_insert_right.mpr ⟨h,hd⟩⟩)
  refine le_trans (Finset.card_le_card ?_) (Finset.card_insert_le B _)
  intro E he
  obtain ⟨hm,hu⟩ := mem_untouched.mp he
  exact Finset.mem_insert.mpr (or_iff_not_imp_left.mpr fun hne => mem_untouched.mpr
    ⟨hm,Finset.disjoint_insert_right.mpr ⟨Finset.disjoint_right.mp (hp E hm B hb hne) hx,hu⟩⟩)

end Window

open Window in
/-- The extremal cuts determine the two groups uniquely. -/
structure Window (J : Finset I) (w : List I) (G : Finset (Finset I)) (q : ℕ) where
  a : ℕ
  b : ℕ
  ab : a ≤ b
  last : b ≤ w.length
  size : ∀ B ∈ G, 2 ≤ B.card
  left_card : (completed G (cutAt J w a)).card = q
  right_card : (untouched G (cutAt J w b)).card = q
  first_completed : ∀ t < a, (completed G (cutAt J w t)).card < q
  last_untouched : ∀ t, b < t → (untouched G (cutAt J w t)).card < q
  open_start : (openBlocks G (cutAt J w a)).card ≤ 5

namespace Window

/-- The abstract path argument needs only the global bound at each prefix. -/
theorem of_walk {r : Finset I → ℕ} {d : ℕ} (hw : Walk r d J Y w)
    (hp : ∀ B ∈ G, ∀ E ∈ G, B ≠ E → Disjoint B E) (hs : ∀ B ∈ G, 2 ≤ B.card)
    (hj : ∀ B ∈ G, Disjoint B J) (hy : ∀ B ∈ G, B ⊆ Y)
    (ho : ∀ t ≤ w.length, (openBlocks G (cutAt J w t)).card ≤ 6)
    (hq : 0 < q) (hn : 2 * q + 5 ≤ G.card) : Nonempty (Window J w G q) := by
  have nz (B) (hb : B ∈ G) : B.Nonempty :=
    Finset.card_pos.mp (lt_of_lt_of_le (by decide : 0 < 2) (hs B hb))
  have st : completed G (cutAt J w 0) = ∅ := by
    simp only [cutAt,List.take_zero,List.toFinset_nil,Finset.union_empty]
    refine Finset.eq_empty_iff_forall_notMem.mpr ?_
    intro B hb
    obtain ⟨hb,hu⟩ := mem_completed.mp hb
    obtain ⟨x,hx⟩ := nz B hb
    exact Finset.disjoint_left.mp (hj B hb) hx (hu hx)
  have en : completed G (cutAt J w w.length) = G := by
    rw [hw.last]
    exact Finset.filter_true_of_mem hy
  have stop : untouched G (cutAt J w w.length) = ∅ := by
    rw [hw.last]
    refine Finset.eq_empty_iff_forall_notMem.mpr ?_
    intro B hb
    obtain ⟨hb,hd⟩ := mem_untouched.mp hb
    obtain ⟨x,hx⟩ := nz B hb
    exact Finset.disjoint_left.mp hd hx (hy B hb hx)
  have ex : ∃ a, q ≤ (completed G (cutAt J w a)).card :=
    ⟨w.length,by rw [en]; omega⟩
  have ey : ∃ b, (untouched G (cutAt J w b)).card < q :=
    ⟨w.length,by rw [stop,Finset.card_empty]; exact hq⟩
  have hmin := Nat.find_spec ex
  have hmax := Nat.find_spec ey
  have hlen := Nat.find_min' ex (m := w.length) (by rw [en]; omega)
  have hlen' := Nat.find_min' ey (m := w.length) (by rw [stop,Finset.card_empty]; exact hq)
  obtain ⟨a,ha⟩ := Nat.exists_eq_succ_of_ne_zero (n := Nat.find ex) (by
    intro e
    rw [e,st,Finset.card_empty] at hmin
    omega)
  have hprev : (completed G (cutAt J w a)).card < q :=
    lt_of_not_ge (Nat.find_min ex (by omega : a < Nat.find ex))
  rw [ha,Nat.succ_eq_add_one] at hmin
  have step := prefix_succ (J := J) (w := w) (by omega : a < w.length)
  have hc := completion (Q := cutAt J w a) (x := w[a]) hp hs (by rw [← step]; omega)
  rw [← step] at hc
  have op := ho a (by omega)
  have cov := cover_card G (cutAt J w (a+1))
  have av : q ≤ (untouched G (cutAt J w (a+1))).card := by omega
  have hlt : a+1 < Nat.find ey := by
    by_contra! e
    have hsub : untouched G (cutAt J w (a+1)) ⊆ untouched G (cutAt J w (Nat.find ey)) := by
      intro B hb
      obtain ⟨hb,hd⟩ := mem_untouched.mp hb
      exact mem_untouched.mpr ⟨hb,hd.mono_right (prefix_mono e)⟩
    exact hmax.not_ge (av.trans (Finset.card_le_card hsub))
  obtain ⟨b,hb⟩ := Nat.exists_eq_succ_of_ne_zero (n := Nat.find ey) (by omega)
  have hpre : q ≤ (untouched G (cutAt J w b)).card :=
    le_of_not_gt (Nat.find_min ey (by omega : b < Nat.find ey))
  have step' := prefix_succ (J := J) (w := w) (by omega : b < w.length)
  have hu := untouched_step hp w[b] (cutAt J w b)
  rw [← step'] at hu
  rw [hb,Nat.succ_eq_add_one] at hmax
  refine ⟨⟨a+1,b,by omega,by omega,hs,by omega,by omega,?_,?_,by omega⟩⟩
  · intro t ht
    exact lt_of_not_ge (Nat.find_min ex (by omega : t < Nat.find ex))
  · intro t ht
    refine lt_of_le_of_lt (Finset.card_le_card ?_) hmax
    intro B hB
    obtain ⟨hB,hd⟩ := mem_untouched.mp hB
    exact mem_untouched.mpr ⟨hB,hd.mono_right (prefix_mono ht)⟩

end Window
end TTOrder
