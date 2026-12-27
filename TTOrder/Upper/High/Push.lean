module

public import TTOrder.Upper.High.Rules

/-! The two exchange arguments for high intervals. No continuation is
supplied to the algorithm. We use it only to prove completeness. -/

@[expose] public section
namespace TTOrder

variable {I : Type} [DecidableEq I] {r : Finset I → ℕ} {b : ℕ}
  {J P X Y G : Finset I} {w : List I} {z : I}

/-- Move the start of a walk forward by union, dropping repeated axes.
It suffices to certify the unions of the cuts actually visited. -/
theorem walk_extend_by_union (hw : Walk r b P G w) (hp : P ⊆ X) (hx : X ⊆ G)
    (hr : ∀ t ≤ w.length, r (X ∪ cutAt P w t) ≤ b) :
    Walk r b X G (w.filter (· ∉ X)) := by
  refine ⟨hx, List.Nodup.filter _ hw.2.1, ?_, ?_⟩
  · ext i
    simp only [List.mem_toFinset, List.mem_filter, hw.mem, decide_eq_true_eq, Finset.mem_sdiff]
    exact ⟨fun ⟨⟨hi, _⟩, hn⟩ => ⟨hi, hn⟩, fun ⟨hi, hn⟩ => ⟨⟨hi, mt (@hp i) hn⟩, hn⟩⟩
  · intro t ht
    obtain ⟨j, hj, he⟩ := prefix_filter_orig _ ht
    have eq : cutAt X (w.filter (· ∉ X)) t = X ∪ cutAt P w j := by
      ext i
      simp only [cutAt, he, Finset.mem_union, List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
      by_cases hi : i ∈ X
      · simp [hi]
      · simp [hi, mt (@hp i) hi]
    rw [eq]
    exact hr j hj

/-- From rank three, every cut of an existing solution can be unioned
with the new start without exceeding the rank budget. -/
theorem high_merge (rules : HighRules r J G) (sol : Reach r 4 P G)
    (hp : J ⊆ P) (hx : P ⊆ X) (hg : X ⊆ G) (hr : r X = 3) :
    Reach r 4 X G := by
  obtain ⟨w, hw⟩ := sol
  refine ⟨_, walk_extend_by_union hw hx hg ?_⟩
  intro t ht
  obtain ⟨hl, hu⟩ := hw.inside ht
  have hq := hw.2.2.2 t ht
  exact (((rules.step X _ ⟨hp.trans hx, hg⟩ ⟨hp.trans hl, hu⟩ (by omega) hq).1 hr).1).trans hq

namespace High

/-- If extending X by z still has rank four, then X itself has rank four
or more. The key intersection in the equality clause is the original P. -/
private theorem four_before (rules : HighRules r J G) (hp : J ⊆ P) (hr : r P = 4)
    (hz : z ∈ G) (hg : r (insert z P) ≤ 4)
    (hx : P ⊆ X) (hu : X ⊆ G) (hn : z ∉ X) (hf : 4 ≤ r (insert z X)) :
    4 ≤ r X := by
  have h₀ := rules.lower X (hp.trans hx) hu
  by_contra! hlt
  have hstep := (rules.step X (insert z P) ⟨hp.trans hx, hu⟩
    ⟨hp.trans (Finset.subset_insert ..), Finset.insert_subset hz (hx.trans hu)⟩
    hlt.le hg).1 (by omega)
  rw [Finset.union_insert, Finset.union_eq_left.mpr hx, Finset.inter_insert_of_notMem hn,
    Finset.inter_eq_right.mpr hx] at hstep
  have := hstep.2 (le_antisymm hstep.1 (hg.trans hf))
  omega

/-- Extend by z at the next cut of the original solution. -/
private theorem carry (rules : HighRules r J G) (hp : J ⊆ P) (hr : r P = 4)
    (hz : z ∈ G) (hg : r (insert z P) ≤ 4)
    (hx : P ⊆ X) (hy : X ⊆ Y) (hu : Y ⊆ G)
    (ha : r (insert z X) ≤ 4) (hb : r Y ≤ 4) : r (insert z Y) ≤ 4 := by
  by_cases hn : z ∈ Y
  · rwa [Finset.insert_eq_of_mem hn]
  have hj := hp.trans hx
  have hs := rules.step (insert z X) Y
    ⟨hj.trans (Finset.subset_insert ..), Finset.insert_subset hz (hy.trans hu)⟩
    ⟨hj.trans hy, hu⟩ ha hb
  rw [Finset.insert_union, Finset.union_eq_right.mpr hy, Finset.insert_inter_of_notMem hn,
    Finset.inter_eq_left.mpr hy] at hs
  have hl := rules.lower (insert z X) (hj.trans (Finset.subset_insert ..))
    (Finset.insert_subset hz (hy.trans hu))
  rcases (show r (insert z X) = 3 ∨ 4 ≤ r (insert z X) by omega) with he | hf
  · exact (hs.1 he).1.trans hb
  · exact hs.2 (four_before rules hp hr hz hg hx (hy.trans hu) (mt (@hy z) hn) hf)

end High

/-- At a rank-four start, any good new axis preserves solvability. -/
theorem push_step (rules : HighRules r J G) (sol : Reach r 4 P G)
    (hp : J ⊆ P) (hz : z ∈ G \ P) (hr : r P = 4)
    (hg : r (insert z P) ≤ 4) : Reach r 4 (insert z P) G := by
  obtain ⟨w, hw⟩ := sol
  have hzG := (Finset.mem_sdiff.mp hz).1
  have hgood (t : ℕ) (ht : t ≤ w.length) : r (insert z (cutAt P w t)) ≤ 4 := by
    induction t with
    | zero => simpa [cutAt] using hg
    | succ t ih =>
      have ht' := Nat.le_of_succ_le ht
      exact High.carry rules hp hr hzG hg (hw.inside ht').1
        (prefix_mono (Nat.le_succ t)) (hw.inside ht).2 (ih ht') (hw.2.2.2 _ ht)
  refine ⟨_, walk_extend_by_union hw (Finset.subset_insert z P) (Finset.insert_subset hzG hw.1) ?_⟩
  intro t ht
  rw [Finset.insert_union, Finset.union_eq_right.mpr (hw.inside ht).1]
  exact hgood t ht

end TTOrder
