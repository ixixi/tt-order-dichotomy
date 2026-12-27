module

public import TTOrder.Cost.FlatBook.Boundary

/-! The flat catalogue contains each usable interior once, paired with
one valid pair of exterior groups, all in the given order of axis names. -/

@[expose] public section
namespace TTOrder.FlatBook
open Queue Search

variable {I K : Type} [DecidableEq I] [Fintype I] [Field K] {n : I → ℕ}

structure Correct (v : View I) (T : Tensor K n) (l : List Entry) : Prop where
  nodup : (l.map Prod.fst).Nodup
  sound : ∀ p ∈ l, ∃ B X Y, (v.key B,v.key X,v.key Y) = p ∧
    StrongSide T 2 B ∧ RankBoundary T 2 B X Y
  complete : ∀ B, Usable T B → v.key B ∈ l.map Prod.fst

variable {v : View I} {T : Tensor K n} {r : Ask} {l : List Entry}

theorem Correct.mem (h : Correct v T l) {B : Finset I} :
    v.key B ∈ l.map Prod.fst ↔ Usable T B := by
  refine ⟨fun hw => ?_,h.complete B⟩
  obtain ⟨p,hp,he⟩ := List.mem_map.mp hw
  obtain ⟨C,X,Y,rfl,hc,hb⟩ := h.sound p hp
  have hCB : C = B := v.inj he
  subst C
  exact ⟨hc,X,Y,hb⟩

theorem Correct.size (h : Correct v T l) :
    l.length ≤ 4 * Fintype.card I - 6 := by
  have hs : (l.map Prod.fst).toFinset ⊆ (keys T).image v.key := by
    intro x hx
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hx)
    obtain ⟨B,X,Y,rfl,hb,hb'⟩ := h.sound p hp
    exact Finset.mem_image.mpr ⟨B,mem_keys.mpr ⟨hb,X,Y,hb'⟩,rfl⟩
  refine le_trans ?_ (keys_bound T)
  rw [← List.length_map (f := Prod.fst),← List.toFinset_card_of_nodup h.nodup]
  exact (Finset.card_le_card hs).trans Finset.card_image_le

variable [Infinite K]

theorem entries_correct (h : Accurate v T r) (hl : LinkedAt T 2) :
    Correct v T (entries (v.order.map v.name) r) := by
  have he : (entries (ground v) r).map Prod.fst =
      (candidates (ground v) r).filter (accept (ground v) r) := by
    simp [entries,Function.comp_def]
  change Correct v T (entries (ground v) r)
  constructor
  · rw [he]
    exact List.Nodup.filter _ (List.nodup_dedup _)
  · intro p hp
    obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hp
    obtain ⟨hw,ha⟩ := List.mem_filter.mp hw
    obtain ⟨B,rfl⟩ := h.candidate_key hw
    obtain ⟨hb,L,R,hb'⟩ := (h.accept_key hl B).mp ha
    obtain ⟨X,hX,hb''⟩ := h.left_sound (h.choices_complete hl hb')
    exact ⟨B,X,(X ∪ B)ᶜ,by simp only [← hX,rest_key],hb,hb''⟩
  · intro B hb
    rw [he,List.mem_filter]
    exact ⟨h.strong_candidate hl hb.1,(h.accept_key hl B).mpr hb⟩

end TTOrder.FlatBook
