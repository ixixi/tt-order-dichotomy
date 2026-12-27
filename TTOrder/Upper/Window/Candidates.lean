module

public import TTOrder.Upper.Window.Cuts

/-! The same two groups stay frozen throughout the interval. Candidates
start after its first cut and finish by its last cut. Their local orders
are the restrictions of the original word. -/

@[expose] public section
namespace TTOrder.Window

variable {I : Type} [DecidableEq I] {J Y Q B E : Finset I} {w : List I}
  {G : Finset (Finset I)} {q t u v : ℕ} (W : Window J w G q)

def left := completed G (cutAt J w W.a)
def right := untouched G (cutAt J w W.b)
def candidates := untouched G (cutAt J w W.a) ∩ completed G (cutAt J w W.b)

theorem left_subset : W.left ⊆ G := Finset.filter_subset _ _
theorem right_subset : W.right ⊆ G := Finset.filter_subset _ _

theorem left_frozen (ht : W.a ≤ t) (B) (hb : B ∈ W.left) : B ⊆ cutAt J w t :=
  (mem_completed.mp hb).2.trans (prefix_mono ht)

theorem right_frozen (ht : t ≤ W.b) (B) (hb : B ∈ W.right) : Disjoint B (cutAt J w t) :=
  (mem_untouched.mp hb).2.mono_right (prefix_mono ht)

theorem disjoint : Disjoint W.left W.right := by
  apply Finset.disjoint_left.mpr
  intro B hb hr
  obtain ⟨x,hx,_⟩ := Finset.one_lt_card.mp (W.size _ (W.left_subset hb))
  exact Finset.disjoint_left.mp (W.right_frozen le_rfl B hr) hx (W.left_frozen W.ab B hb hx)

theorem mem_candidates : B ∈ W.candidates ↔
    B ∈ G ∧ Disjoint B (cutAt J w W.a) ∧ B ⊆ cutAt J w W.b := by
  rw [candidates,Finset.mem_inter,mem_untouched,mem_completed]
  tauto

theorem before (hb : B ∈ W.candidates) (ht : t ≤ W.a) : Disjoint B (cutAt J w t) :=
  (W.mem_candidates.mp hb).2.1.mono_right (prefix_mono ht)

theorem after (hb : B ∈ W.candidates) (ht : W.b ≤ t) : B ⊆ cutAt J w t :=
  (W.mem_candidates.mp hb).2.2.trans (prefix_mono ht)

theorem outside_groups (hb : B ∈ W.candidates) : B ∉ W.left ∪ W.right := by
  obtain ⟨x,hx,_⟩ := Finset.one_lt_card.mp (W.size B (W.mem_candidates.mp hb).1)
  intro hm
  rcases Finset.mem_union.mp hm with h | h
  · exact Finset.disjoint_left.mp (W.before hb le_rfl) hx (W.left_frozen le_rfl B h hx)
  · exact Finset.disjoint_left.mp (W.right_frozen le_rfl B h) hx (W.after hb le_rfl hx)

/-- The two open counts charge only blocks still being tracked. -/
theorem candidate_count :
    G.card ≤ W.candidates.card + 2*q +
      (openBlocks G (cutAt J w W.a)).card + (openBlocks G (cutAt J w W.b)).card := by
  have ha := cover_card G (cutAt J w W.a)
  have hb := cover_card G (cutAt J w W.b)
  rw [W.left_card] at ha
  rw [W.right_card] at hb
  have hu := Finset.card_union_add_card_inter (untouched G (cutAt J w W.a))
    (completed G (cutAt J w W.b))
  have hle := Finset.card_le_card (Finset.union_subset
    (show untouched G (cutAt J w W.a) ⊆ G from Finset.filter_subset _ _)
    (show completed G (cutAt J w W.b) ⊆ G from Finset.filter_subset _ _))
  unfold candidates
  omega

theorem interior (hb : B ∈ W.candidates) (ho : B ∈ openBlocks G (cutAt J w t)) :
    W.a < t ∧ t < W.b := by
  obtain ⟨_,hi,hu⟩ := mem_openBlocks.mp ho
  exact ⟨lt_of_not_ge fun h => touched_iff.mp hi (W.before hb h),
    lt_of_not_ge fun h => hu (W.after hb h)⟩

/-- The set of times at which a given block is open is an interval. -/
theorem open_between (htu : t ≤ u) (huv : u ≤ v)
    (ht : B ∈ openBlocks G (cutAt J w t)) (hv : B ∈ openBlocks G (cutAt J w v)) :
    B ∈ openBlocks G (cutAt J w u) := by
  obtain ⟨hb,hi,_⟩ := mem_openBlocks.mp ht
  exact mem_openBlocks.mpr ⟨hb,touched_iff.mpr fun hd =>
    touched_iff.mp hi (hd.mono_right (prefix_mono htu)),
    fun h => (mem_openBlocks.mp hv).2.2 (h.trans (prefix_mono huv))⟩

/-- At each step either the internal cut or its exterior is unchanged. -/
theorem step (ht : t < w.length) (B J : Finset I) :
    B ∩ cutAt J w (t+1) = B ∩ cutAt J w t ∨
    cutAt J w (t+1) \ B = cutAt J w t \ B := by
  rw [prefix_succ ht]
  by_cases h : w[t] ∈ B
  · exact .inr (Finset.insert_sdiff_of_mem _ h)
  exact .inl (Finset.inter_insert_of_notMem h)

/-- The axes of a candidate occur exactly once in the induced word. -/
theorem induced {r : Finset I → ℕ} {d : ℕ} (hw : Walk r d J Y w) (hb : B ∈ W.candidates) :
    (w.filter (· ∈ B)).Nodup ∧ (w.filter (· ∈ B)).toFinset = B := by
  have hj : Disjoint B J := (W.before hb le_rfl).mono_right Finset.subset_union_left
  have hy := (W.after hb W.last).trans hw.last.le
  refine ⟨List.Nodup.filter _ hw.2.1,?_⟩
  ext i
  simp only [List.mem_toFinset,List.mem_filter,hw.mem,decide_eq_true_eq]
  exact ⟨And.right,fun h => ⟨⟨hy h,Finset.disjoint_left.mp hj h⟩,h⟩⟩

/-- Every nontrivial cut of the induced order is seen at an open time
strictly inside the window. -/
theorem induced_cut {r : Finset I → ℕ} {d : ℕ} (hw : Walk r d J Y w) (hb : B ∈ W.candidates)
    (ht : 0 < t) (hu : t < (w.filter (· ∈ B)).length) :
    ∃ u, W.a < u ∧ u < W.b ∧ B ∈ openBlocks G (cutAt J w u) ∧
      B ∩ cutAt J w u = ((w.filter (· ∈ B)).take t).toFinset := by
  obtain ⟨hd,he⟩ := W.induced hw hb
  obtain ⟨u,_,hu'⟩ := prefix_filter_orig _ hu.le
  have hj : Disjoint B J := (W.before hb le_rfl).mono_right Finset.subset_union_left
  have eq : B ∩ cutAt J w u = ((w.filter (· ∈ B)).take t).toFinset := by
    ext i
    simp only [hu',Finset.mem_inter,cutAt,Finset.mem_union,List.mem_toFinset,
      List.mem_filter,decide_eq_true_eq]
    by_cases h : i ∈ B
    · simp [h,Finset.disjoint_left.mp hj h]
    simp [h]
  have card : (B ∩ cutAt J w u).card = t := by
    rw [eq,List.toFinset_card_of_nodup hd.take,List.length_take,Nat.min_eq_left hu.le]
  have len := List.toFinset_card_of_nodup hd
  rw [he] at len
  have ho : B ∈ openBlocks G (cutAt J w u) := by
    refine mem_openBlocks.mpr ⟨(W.mem_candidates.mp hb).1,Finset.card_pos.mp (by omega),?_⟩
    intro h
    rw [Finset.inter_eq_left.mpr h] at card
    omega
  exact ⟨u,(W.interior hb ho).1,(W.interior hb ho).2,ho,eq⟩

theorem exists_open {r : Finset I → ℕ} {d : ℕ} (hw : Walk r d J Y w)
    (hb : B ∈ W.candidates) : ∃ t, W.a < t ∧ t < W.b ∧ B ∈ openBlocks G (cutAt J w t) := by
  obtain ⟨hd,he⟩ := W.induced hw hb
  have hl := List.toFinset_card_of_nodup hd
  rw [he] at hl
  have hs := W.size B (W.mem_candidates.mp hb).1
  obtain ⟨t,ha,hb,ho,_⟩ := W.induced_cut hw hb (t := 1) (by decide) (by omega)
  exact ⟨t,ha,hb,ho⟩

end TTOrder.Window
