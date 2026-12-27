module

public import TTOrder.Upper.Window.Candidates
public import TTOrder.Algebra.Module

/-! Apply the counting argument at an actual rank witness. The global
opening bound constructs the window. The stronger bound inside the
window uses only the selected family and the two frozen groups. -/

@[expose] public section
namespace TTOrder.Window

open Product Module

variable {I K : Type} [DecidableEq I] [Fintype I] [Field K] {n : I → ℕ}
  {T : Tensor K n} {J L R S Y B Q : Finset I} {w : List I}
  {F G : Finset (Finset I)} {q t : ℕ}
  {p : Pivot T (outer T L R S) Sᶜ (cutRank T S)}
  {A : Subalgebra K (Matrix (Fin (cutRank T S)) (Fin (cutRank T S)) K)}

/-- The single-axis test of the original tensor has no successful choice. -/
def NoSingle (T : Tensor K n) (J S : Finset I) : Prop :=
  ∀ i ∈ S \ J, cutRank T (S.erase i) ≤ 4 →
    partialRank T (S.erase i) Sᶜ ≠ cutRank T (S.erase i)

variable [Infinite K]

theorem erase_rank (hw : Witness T L R S) (hb : B ∈ family T L R S) :
    L ⊆ S \ B ∧ cutRank T (S \ B) = cutRank T S ∧
      partialRank T (S \ B) Sᶜ = cutRank T (S \ B) := by
  obtain ⟨i,hi,rfl⟩ := mem_blocks.mp hb
  have h := implication_cube_four (partialRank_sound T) (LocalGain.cap (gain_local T) 4)
    hw.left hw.right hw.rank hw.good {i} (by rintro _ rfl; exact hi)
  have eq : eraseBlocks (test T) L R S {i} = S \ part (test T) L R i := by
    classical
    ext x
    simp [eraseBlocks,mem_part]
  rw [eq] at h
  refine ⟨h.1,h.2.2,le_antisymm (partialRank_sound T (Finset.Subset.refl _)
    (disjoint_compl_right.mono_left Finset.sdiff_subset)) ?_⟩
  rw [h.2.2,hw.rank]
  exact partialRank_mono T (disjoint_compl_right.mono_left Finset.sdiff_subset) h.1
    (fun i hi => Finset.mem_compl.mpr (Finset.disjoint_right.mp hw.right hi))

/-- The forward path projection is independent of any choice of candidate. -/
theorem project_block (hw : Witness T L R S) (hj : J ⊆ L) (hb : B ∈ family T L R S)
    (h : Walk (cutRank T) 4 J S w) :
    Walk (cutRank T) 4 J (S \ B) (w.filter (· ∈ S \ B)) := by
  obtain ⟨hl,hr,_⟩ := erase_rank hw hb
  exact project_walk (RingHom.id K) (hj.trans hl) Finset.sdiff_subset
    (witness_projection (RingHom.id K) Finset.sdiff_subset hl hw.right (hr.trans hw.rank)) h

theorem block_size (hw : Witness T L R S) (hj : J ⊆ L) (hn : NoSingle T J S)
    (B) (hb : B ∈ family T L R S) : 2 ≤ B.card := by
  by_contra! h
  obtain ⟨i,hi⟩ := block_nonempty hb
  have he : B = {i} := by
    ext j
    exact ⟨fun h' => Finset.mem_singleton.mpr (Finset.card_le_one.mp (by omega) j h' i hi),
      fun h' => (Finset.mem_singleton.mp h').symm ▸ hi⟩
  have hx := block_subset hw.follows hb hi
  have hj' := Finset.disjoint_right.mp ((core_disjoint hb).mono_left (hj.trans hw.bottom.1)) hi
  obtain ⟨_,hr,hp⟩ := erase_rank hw hb
  rw [he,Finset.sdiff_singleton_eq_erase] at hr hp
  exact hn i (Finset.mem_sdiff.mpr ⟨hx,hj'⟩) (hr.trans_le hw.good) hp

omit [Fintype I] in
theorem open_subset (h : G ⊆ F) (Q : Finset I) : openBlocks G Q ⊆ openBlocks F Q := by
  intro B hb
  obtain ⟨hm,hi,hn⟩ := mem_openBlocks.mp hb
  exact mem_openBlocks.mpr ⟨h hm,hi,hn⟩

/-- The goal Y may be the original target or one with an untracked block removed. -/
theorem of_tensor (ht : T ≠ 0) (hw : Witness T L R S) (hj : J ⊆ L)
    (hs : ∀ B ∈ G, 2 ≤ B.card) (hg : G ⊆ family T L R S)
    (hy : ∀ B ∈ G, B ⊆ Y) (h : Walk (cutRank T) 4 J Y w)
    (hq : 0 < q) (hn : 2*q + 5 ≤ G.card) : Nonempty (Window J w G q) :=
  of_walk h (fun _ hb _ he => blocks_disjoint (hg hb) (hg he)) hs
    (fun _ hb => (core_disjoint (hg hb)).symm.mono_right (hj.trans hw.bottom.1)) hy
    (fun t hlen => (Finset.card_le_card (open_subset hg _)).trans
      (open_le_six ht hw (h.2.2.2 t hlen))) hq hn

/-- Empty sets of tracked openings cost nothing. For a nonempty set,
faithfulness in dimension at most three yields the sharper local bound. -/
theorem local_bound (W : Window J w G (spanningSize (finrank K A)))
    (ht : T ≠ 0) (hw : Witness T L R S) (hf : UniformFamily p.V (family T L R S) F A)
    (hg : G ⊆ F) (h : Walk (cutRank T) 4 J Y w)
    (ha : W.a ≤ t) (hb : t ≤ W.b) :
    (openBlocks G (cutAt J w t)).card ≤ 4 - finrank K A := by
  have good := h.2.2.2 t (hb.trans W.last)
  rcases Nat.eq_zero_or_pos (openBlocks G (cutAt J w t)).card with hz | hp
  · rw [hz]; exact Nat.zero_le _
  have h' := hw.frozen_budget ht hf (W.left_subset.trans hg) (W.right_subset.trans hg)
    W.left_card W.right_card (W.left_frozen ha) (W.right_frozen hb)
    (open_subset hg _) (Finset.card_pos.mp hp) good
  omega

theorem local_count (W : Window J w G (spanningSize (finrank K A)))
    (ht : T ≠ 0) (hw : Witness T L R S) (hf : UniformFamily p.V (family T L R S) F A)
    (hg : G ⊆ F) (h : Walk (cutRank T) 4 J Y w) :
    G.card ≤ W.candidates.card + 2 * spanningSize (finrank K A) + 2 * (4 - finrank K A) := by
  have ha := W.local_bound ht hw hf hg h le_rfl W.ab
  have hb := W.local_bound ht hw hf hg h W.ab le_rfl
  have hc := W.candidate_count
  omega

/-- No block is deleted for the rejection argument. The contradiction
comes from an actual open time, including when the algebra has dimension five. -/
theorem reject (ht : T ≠ 0) (hw : Witness T L R S) (hj : J ⊆ L)
    (hs : ∀ B ∈ F, 2 ≤ B.card) (hf : UniformFamily p.V (family T L R S) F A)
    (ha : 4 ≤ finrank K A) : ¬Reach (cutRank T) 4 J S := by
  rintro ⟨w,h⟩
  have q : 0 < spanningSize (finrank K A) ∧ 2 * spanningSize (finrank K A) + 5 ≤ F.card := by
    rw [hf.card]
    have hu := hf.upper
    rcases (by omega : finrank K A = 4 ∨ finrank K A = 5) with he | he <;> rw [he] <;> decide
  obtain ⟨W⟩ := of_tensor ht hw hj hs hf.subset
    (fun _ hb => block_subset hw.follows (hf.subset hb)) h q.1 q.2
  have hc := W.local_count ht hw hf (Finset.Subset.refl F) h
  obtain ⟨B,hb⟩ := Finset.card_pos.mp (by omega : 0 < W.candidates.card)
  obtain ⟨t,h₁,h₂,ho⟩ := W.exists_open h hb
  have he := W.local_bound ht hw hf (Finset.Subset.refl F) h h₁.le h₂.le
  have hp := Finset.card_pos.mpr ⟨B,ho⟩
  omega

/-- The chosen star is fixed before the path is quantified. D is any
dominated subfamily containing that star. -/
theorem after_deletion (ht : T ≠ 0) (hw : Witness T L R S) (hj : J ⊆ L)
    (hs : ∀ B ∈ F, 2 ≤ B.card) (hf : UniformFamily p.V (family T L R S) F A)
    {D : Finset (Finset I)} {star : Finset I} (hd : D ⊆ F) (hstar : star ∈ D)
    (ha : finrank K A ≤ 3) (hc : (if finrank K A = 2 then 8 else 36) ≤ D.card)
    (h : Walk (cutRank T) 4 J (S \ star) w) :
    ∃ W : Window J w (D.erase star) (spanningSize (finrank K A)),
      (if finrank K A = 2 then 1 else 3) ≤ W.candidates.card ∧
      ∀ t, W.a ≤ t → t ≤ W.b →
        (openBlocks (D.erase star) (cutAt J w t)).card ≤ 4 - finrank K A := by
  have hg := (Finset.erase_subset star D).trans hd
  have hy : ∀ B ∈ D.erase star, B ⊆ S \ star := by
    intro B hb
    have hm := hf.subset (hg hb)
    exact Finset.subset_sdiff.mpr ⟨block_subset hw.follows hm,
      blocks_disjoint hm (hf.subset (hd hstar)) (Finset.mem_erase.mp hb).1⟩
  have he := Finset.card_erase_add_one hstar
  have hl := hf.lower
  have cases : finrank K A = 2 ∨ finrank K A = 3 := by omega
  have q : 0 < spanningSize (finrank K A) ∧
      2 * spanningSize (finrank K A) + 5 ≤ (D.erase star).card := by
    rcases cases with e | e <;> rw [e] at hc ⊢ <;> simp [spanningSize,familySize] at hc ⊢ <;> omega
  obtain ⟨W⟩ := of_tensor ht hw hj (fun B hb => hs B (hg hb))
    (hg.trans hf.subset) hy h q.1 q.2
  refine ⟨W,?_,fun _ h₁ h₂ => W.local_bound ht hw hf hg h h₁ h₂⟩
  have count := W.local_count ht hw hf hg h
  have aux (s m : ℕ) (hs : s = 2 ∨ s = 3) (hd : (if s = 2 then 8 else 36) ≤ D.card)
      (hm : (D.erase star).card ≤ m + 2 * spanningSize s + 2 * (4 - s)) :
      (if s = 2 then 1 else 3) ≤ m := by
    rcases hs with rfl | rfl <;> simp [spanningSize,familySize] at hd hm ⊢ <;> omega
  exact aux _ _ cases hc count

end TTOrder.Window
