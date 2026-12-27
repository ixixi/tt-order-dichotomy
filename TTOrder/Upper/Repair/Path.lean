module

public import TTOrder.Walk

/-! Move a block to one gap and insert a second block there.
The conditions for the old prefixes concern only the given walk. -/

@[expose] public section
namespace TTOrder.Repair

open Finset
variable {I : Type} [DecidableEq I] {r : Finset I → ℕ} {b t : ℕ}
  {J Y B E : Finset I} {w u v : List I}

def skip (B : Finset I) (w : List I) := w.filter (· ∉ B)

theorem left_path (h : Walk r b J Y w) (hd : Disjoint J B)
    (hr : ∀ i ≤ w.length, r (cutAt J w i \ B) ≤ b) :
    Walk r b J (Y \ B) (skip B w) := by
  refine ⟨subset_sdiff.mpr ⟨h.1,hd⟩,h.2.1.filter _,?_,?_⟩
  · ext x
    simp only [skip,List.mem_toFinset,List.mem_filter,h.mem,decide_eq_true_eq,mem_sdiff]
    tauto
  · intro i hi
    obtain ⟨j,hj,e⟩ := prefix_filter_orig _ hi
    have he : cutAt J (skip B w) i = cutAt J w j \ B := by
      ext x
      have hx : x ∈ J → x ∉ B := fun h => disjoint_left.mp hd h
      simp only [cutAt,skip,e,mem_union,mem_sdiff,List.mem_toFinset,List.mem_filter,decide_eq_true_eq]
      tauto
    exact he.symm ▸ hr j hj

theorem right_path (h : Walk r b J Y w) (hs : E ∩ Y ⊆ B) (hb : B ⊆ E)
    (hr : ∀ i ≤ w.length, r (cutAt J w i ∪ E) ≤ b) :
    Walk r b (J ∪ E) (Y ∪ E) (skip B w) := by
  refine ⟨union_subset_union h.1 (Subset.refl _),h.2.1.filter _,?_,?_⟩
  · ext x
    have h₁ : x ∈ E → x ∈ Y → x ∈ B := fun he hy => hs (mem_inter.mpr ⟨he,hy⟩)
    have h₂ : x ∈ B → x ∈ E := fun h => hb h
    simp only [skip,List.mem_toFinset,List.mem_filter,h.mem,decide_eq_true_eq,mem_sdiff,mem_union]
    tauto
  · intro i hi
    obtain ⟨j,hj,e⟩ := prefix_filter_orig _ hi
    have he : cutAt (J ∪ E) (skip B w) i = cutAt J w j ∪ E := by
      ext x
      have hx : x ∈ B → x ∈ E := fun h => hb h
      simp only [cutAt,skip,e,mem_union,List.mem_toFinset,List.mem_filter,decide_eq_true_eq]
      tauto
    exact he.symm ▸ hr j hj

def spliceOrder (w : List I) (B : Finset I) (t : ℕ) (u v : List I) : List I :=
  skip B (w.take t) ++ u ++ v ++ skip B (w.drop t)

theorem restore (h : Walk r b J Y w) (ht : t ≤ w.length) (hd : Disjoint J B)
    (hs : E ∩ Y ⊆ B) (hb : B ⊆ E)
    (hl : ∀ i ≤ t, r (cutAt J w i \ B) ≤ b)
    (hr : ∀ i, t ≤ i → i ≤ w.length → r (cutAt J w i ∪ E) ≤ b)
    (hu : Walk r b (cutAt J w t \ B) (cutAt J w t ∪ B) u)
    (hv : Walk r b (cutAt J w t ∪ B) (cutAt J w t ∪ E) v) :
    Walk r b J (Y ∪ E) (spliceOrder w B t u v) := by
  obtain ⟨h₁,h₂⟩ := walk_split (show Walk r b J Y (w.take t ++ w.drop t) by simpa)
  have left : Walk r b J (cutAt J w t \ B) (skip B (w.take t)) := by
    apply left_path h₁ hd
    intro i hi
    rw [List.length_take] at hi
    simpa only [cutAt,List.take_take,Nat.min_eq_left (le_trans hi (min_le_left _ _))]
      using hl i (le_trans hi (min_le_left _ _))
  have right : Walk r b (cutAt J w t ∪ E) (Y ∪ E) (skip B (w.drop t)) := by
    apply right_path h₂ hs hb
    intro i hi
    rw [List.length_drop] at hi
    have he : cutAt (cutAt J w t) (w.drop t) i = cutAt J w (t + i) := by
      simp only [cutAt]
      rw [union_assoc,← List.toFinset_append,List.take_add]
    rw [show J ∪ (w.take t).toFinset = cutAt J w t by rfl,he]
    exact hr _ (Nat.le_add_right _ _) (by omega)
  exact walk_append (walk_append (walk_append left hu) hv) right

end TTOrder.Repair
