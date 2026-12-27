module

public import TTOrder.Cost.FlatBook.Survey

/-! Choice of either orientation of a valid boundary. Both exterior
parts are checked before an entry is made available to the search. -/

@[expose] public section
namespace TTOrder.FlatBook
open Queue Finset Search

variable {I K : Type} [DecidableEq I] [Fintype I] [Field K] {n : I → ℕ}
  {T : Tensor K n} {r : Ask} {v : View I} (h : Accurate v T r)

include h

theorem Accurate.valid_key (B X : Finset I) :
    valid (ground v) r (v.key B) (v.key X) = true ↔
      X.Nonempty ∧ (X ∪ B)ᶜ.Nonempty ∧ min (cutRank T X) 5 ≤ 2 ∧
        min (cutRank T (X ∪ B)ᶜ) 5 ≤ 2 := by
  simp only [valid,rest_key,h.cut_key,Bool.and_eq_true,Bool.not_eq_true',
    decide_eq_false_iff_not,nonempty,decide_eq_true_eq,and_assoc]

theorem Accurate.choices_sound {B : Finset I} {x : Word}
    (hx : x ∈ choices (ground v) r (v.key B)) :
    ∃ X, v.key X = x ∧ RankBoundary T 2 B X (X ∪ B)ᶜ := by
  obtain ⟨hm,hv⟩ := List.mem_filter.mp hx
  obtain ⟨i,hi,hm'⟩ := List.mem_flatMap.mp hm
  obtain ⟨j,hj,hxj⟩ := List.mem_map.mp hm'
  obtain ⟨a,rfl⟩ := ground_preimage v hi
  obtain ⟨b,rfl⟩ := ground_preimage v hj
  rw [h.least_key,diff_key] at hxj
  rw [← hxj,h.valid_key] at hv
  refine ⟨_,hxj,Prepare.boundary_some (p := (a,b)) (w := v.order) ?_⟩
  simp only [Prepare.boundary,High.Query.run_bind,High.Query.run_map,Prepare.cut_run]
  exact ite_eq_left hv

theorem Accurate.left_sound {B : Finset I}
    (hc : choices (ground v) r (v.key B) ≠ []) :
    ∃ X, v.key X = left (ground v) r (v.key B) ∧ RankBoundary T 2 B X (X ∪ B)ᶜ := by
  apply h.choices_sound
  unfold left
  cases he : choices (ground v) r (v.key B) with
  | nil => exact False.elim (hc he)
  | cons x l => exact List.mem_cons_self

variable [Infinite K] (hl : LinkedAt T 2)
include hl

theorem Accurate.choices_complete {B L R : Finset I} (hb : RankBoundary T 2 B L R) :
    choices (ground v) r (v.key B) ≠ [] := by
  obtain ⟨i,hi⟩ := hb.left
  obtain ⟨j,hj⟩ := hb.right
  have hn := Prepare.boundary_success (cover v) hl hb hi hj
  simp only [Prepare.boundary,High.Query.run_bind,High.Query.run_map,Prepare.cut_run] at hn
  apply List.ne_nil_of_mem
  rw [choices,List.mem_filter]
  refine ⟨List.mem_flatMap.mpr ⟨_,ground_mem v i,List.mem_map.mpr
    ⟨_,ground_mem v j,rfl⟩⟩,?_⟩
  rw [h.least_key,diff_key,h.valid_key]
  exact of_not_not fun hh => hn (ite_eq_right hh)

theorem Accurate.accept_key (B : Finset I) :
    accept (ground v) r (v.key B) = true ↔ Usable T B := by
  simp only [accept,neg_key,h.cut_key,Bool.and_eq_true,Bool.not_eq_true',
    decide_eq_false_iff_not,nonempty,decide_eq_true_eq,h.recognizes hl]
  constructor
  · rintro ⟨⟨⟨⟨hb,hc⟩,hr⟩,hh⟩,hx⟩
    obtain ⟨X,_,hX⟩ := h.left_sound hx
    exact ⟨⟨hb,hc,by omega,hh⟩,_,_,hX⟩
  · rintro ⟨⟨hb,hc,hr,hh⟩,L,R,hb'⟩
    exact ⟨⟨⟨⟨hb,hc⟩,by omega⟩,hh⟩,h.choices_complete hl hb'⟩

end TTOrder.FlatBook
