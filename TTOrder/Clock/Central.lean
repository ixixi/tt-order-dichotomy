module

public import TTOrder.Clock.Separated
public import TTOrder.Walk

/-! Order consequences of a local split-guard rank lower bound. The
linear algebra hypothesis is explicit and applies to a single cut.
The first and last endpoint bits require a separate one-sided case. -/

@[expose] public section
namespace TTOrder

variable {K : Type} [Field K] {I : Instance}

def ordinaryAt (S : Finset (Axis I)) : Finset (Ordinary I) :=
  Finset.univ.filter fun v => Sum.inl v ∈ S

def CentralCut (S : Finset (Axis I)) : Prop :=
  7 ≤ (ordinaryAt S).card ∧ 7 ≤ (ordinaryAt Sᶜ).card

def SplitGuard (S : Finset (Axis I)) (s : Bool) : Prop :=
  (∃ i, Sum.inr (s, i) ∈ S) ∧ (∃ i, Sum.inr (s, i) ∉ S)

def Oriented (S : Finset (Axis I)) (s : Bool) : Prop :=
  ∀ i, Sum.inr (s, i) ∈ S ∧ Sum.inr (!s, i) ∉ S

/-- Local input to the order argument. The other endpoint may be split
when both sides contain at least seven ordinary vertices. -/
def SplitGuardBound (K : Type) [Field K] (I : Instance) : Prop :=
  ∀ (S : Finset (Axis I)) (s : Bool), SplitGuard S s → 7 ≤ (ordinaryAt S).card →
    (7 ≤ (ordinaryAt Sᶜ).card ∨ ∀ i, Sum.inr (!s, i) ∉ S) → 6 ≤ cutRank (gadget K I) S

variable {S U : Finset (Axis I)} {w : List (Axis I)} {s d : Bool}

theorem ordinaryAt_mono (h : S ⊆ U) : ordinaryAt S ⊆ ordinaryAt U := by
  intro v hv
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h (Finset.mem_filter.mp hv).2⟩

theorem Oriented.separated (h : Oriented S s) : Separated S := by
  have he (b : Bool) (i : Fin 3) : axisSide S (.inr (b, i)) = decide (b = s) := by
    by_cases hb : b = s
    · subst b
      simp [axisSide, (h i).1]
    · have hn : Sum.inr (b, i) ∉ S := (Bool.eq_not_of_ne hb).symm ▸ (h i).2
      simp [axisSide, hn, hb]
  constructor
  · intro b i
    rw [vertexSide, he, he]
  · rw [vertexSide, vertexSide, he, he]
    cases s <;> decide

theorem Oriented.compl (h : Oriented S s) : Oriented Sᶜ (!s) := by
  intro i
  simpa using And.intro (h i).2 (h i).1

theorem Oriented.eq_of_subset (h : Oriented S s) (h' : Oriented U d) (hle : S ⊆ U) :
    s = d := by
  by_contra hne
  have hs := hle (h 0).1
  rw [Bool.eq_not_of_ne hne] at hs
  exact (h' 0).2 hs

namespace Clock

theorem reverse_prefix (hn : w.Nodup) (hall : w.toFinset = Finset.univ) (t : ℕ) :
    cutAt ∅ w.reverse t = (cutAt ∅ w (w.length - t))ᶜ := by
  let j := w.length - t
  have hd : (w.take j ++ w.drop j).Nodup := by simpa using hn
  ext a
  simp only [cutAt, Finset.empty_union, List.take_reverse, List.toFinset_reverse,
    List.mem_toFinset, Finset.mem_compl]
  have ha : a ∈ w := List.mem_toFinset.mp (hall ▸ Finset.mem_univ a)
  rw [← List.take_append_drop j w, List.mem_append] at ha
  exact ⟨fun h h' => List.disjoint_left.mp hd.disjoint h' h, fun h => ha.resolve_left h⟩

theorem reverse_walk (hw : Walk (cutRank (gadget K I)) 5 ∅ Finset.univ w) :
    Walk (cutRank (gadget K I)) 5 ∅ Finset.univ w.reverse := by
  simpa using walk_reverse hw (cutRank_compl (gadget K I))

/-- A prefix without any endpoint bits cannot have seven ordinary vertices.
Follow the prefix forward until the first endpoint bit is inserted. -/
theorem guard_hit (h : SplitGuardBound K I)
    (hw : Walk (cutRank (gadget K I)) 5 ∅ Finset.univ w) {t : ℕ} (ht : t ≤ w.length) :
    7 ≤ (ordinaryAt (cutAt ∅ w t)).card → ∃ s i, Sum.inr (s, i) ∈ cutAt ∅ w t := by
  induction ht using Nat.decreasingInduction with
  | self =>
    intro _
    exact ⟨false, 0, by rw [hw.last]; exact Finset.mem_univ _⟩
  | of_succ t ht ih =>
    intro hn
    have hnext := hn.trans (Finset.card_le_card
      (ordinaryAt_mono (prefix_mono (w := w) (J := ∅) (Nat.le_succ t))))
    obtain ⟨s, i, hi⟩ := ih hnext
    by_contra hempty
    have hone (b : Bool) (j : Fin 3) (hj : Sum.inr (b, j) ∈ cutAt ∅ w (t + 1)) :
        b = s ∧ j = i := by
      have he (r : Bool) (u : Fin 3) (hu : Sum.inr (r, u) ∈ cutAt ∅ w (t + 1)) :
          Sum.inr (r, u) = w[t] := by
        rw [prefix_succ ht] at hu
        exact (Finset.mem_insert.mp hu).resolve_right fun hv => hempty ⟨r, u, hv⟩
      exact Prod.mk.inj (Sum.inr.inj ((he b j hj).trans (he s i hi).symm))
    have hj : ∃ j : Fin 3, j ≠ i := (by decide : ∀ r : Fin 3, ∃ j, j ≠ r) i
    obtain ⟨j, hj⟩ := hj
    have hs : SplitGuard (cutAt ∅ w (t+1)) s :=
      ⟨⟨i, hi⟩, j, fun h' => hj (hone s j h').2⟩
    have ho (k : Fin 3) : Sum.inr (!s, k) ∉ cutAt ∅ w (t+1) := by
      intro hk
      exact (Bool.not_eq_self s).mp (hone _ _ hk).1
    have hr := h _ _ hs hnext (.inr ho)
    have hu := hw.2.2.2 (t + 1) ht
    omega

theorem oriented_at (h : SplitGuardBound K I)
    (hw : Walk (cutRank (gadget K I)) 5 ∅ Finset.univ w)
    {t : ℕ} (ht : t ≤ w.length) (hc : CentralCut (cutAt ∅ w t)) :
    ∃ s, Oriented (cutAt ∅ w t) s := by
  obtain ⟨s, i, hi⟩ := guard_hit h hw ht hc.1
  have hu : w.toFinset = Finset.univ := by simpa using hw.2.2.1
  have he : cutAt ∅ w.reverse (w.length - t) = (cutAt ∅ w t)ᶜ := by
    rw [reverse_prefix hw.2.1 hu, Nat.sub_sub_self ht]
  have hd := guard_hit h (reverse_walk hw)
    (t := w.length - t) (by simp)
  rw [he] at hd
  obtain ⟨b, j, hj⟩ := hd hc.2
  have hnr := Finset.mem_compl.mp hj
  have hn (u : Bool) (k : Fin 3) (hk : Sum.inr (u, k) ∈ cutAt ∅ w t) (l : Fin 3) :
      Sum.inr (u, l) ∈ cutAt ∅ w t := by
    by_contra hl
    have hr := h _ u ⟨⟨k, hk⟩, l, hl⟩ hc.1 (.inl hc.2)
    have hp := hw.2.2.2 _ ht
    omega
  have hne : b ≠ s := by
    rintro rfl
    exact hnr (hn _ _ hi j)
  rw [Bool.eq_not_of_ne hne] at hnr
  exact ⟨s, fun k => ⟨hn _ _ hi k, fun hk => hnr (hn _ _ hk j)⟩⟩

end Clock

/-- One orientation works simultaneously at every central time. -/
theorem central_orientation_of_split_bound (h : SplitGuardBound K I)
    (hw : Fits (gadget K I) 5 w) :
    ∃ s, ∀ t ≤ w.length, CentralCut (cutAt ∅ w t) → Oriented (cutAt ∅ w t) s := by
  have hw' := (walk_univ_iff _ (by decide : 1 ≤ 5)).mpr hw
  by_cases he : ∃ t ≤ w.length, CentralCut (cutAt ∅ w t)
  · obtain ⟨t, ht, hc⟩ := he
    obtain ⟨s, hs⟩ := Clock.oriented_at h hw' ht hc
    refine ⟨s, ?_⟩
    intro u hu hc'
    obtain ⟨d, hd⟩ := Clock.oriented_at h hw' hu hc'
    have heq : s = d := by
      rcases le_total t u with htu | hut
      · exact hs.eq_of_subset hd (prefix_mono htu)
      · exact (hd.eq_of_subset hs (prefix_mono hut)).symm
    exact heq.symm ▸ hd
  · exact ⟨false, fun t ht hc => (he ⟨t, ht, hc⟩).elim⟩

/-- Reverse the entire order if necessary to put the start of the clock on the left. -/
theorem orient_start_of_split_bound (h : SplitGuardBound K I)
    (hw : Fits (gadget K I) 5 w) :
    ∃ u, (u = w ∨ u = w.reverse) ∧ Fits (gadget K I) 5 u ∧
      ∀ t ≤ u.length, CentralCut (cutAt ∅ u t) → Oriented (cutAt ∅ u t) false := by
  obtain ⟨s, hs⟩ := central_orientation_of_split_bound h hw
  cases s with
  | false => exact ⟨w, .inl rfl, hw, hs⟩
  | true =>
    have he := walk_univ_iff (w := w) (gadget K I) (by decide : 1 ≤ 5)
    refine ⟨w.reverse, .inr rfl, (walk_univ_iff _ (by decide)).mp
      (Clock.reverse_walk (he.mpr hw)), ?_⟩
    intro t _ hc
    rw [Clock.reverse_prefix hw.1 hw.2.1] at hc ⊢
    unfold CentralCut at hc
    rw [compl_compl] at hc
    exact (hs _ (Nat.sub_le _ _) ⟨hc.2, hc.1⟩).compl

end TTOrder
