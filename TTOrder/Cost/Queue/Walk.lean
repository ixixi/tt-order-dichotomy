module

public import TTOrder.Cost.Queue.Search

/-! Validate a proposed path against a canonical cut test. Intermediate
keys are put back in ground order before each call. -/

@[expose] public section
namespace TTOrder.Queue

open Finset

def minus (s t : Word) : Word := s.filter fun i => !(decide (i ∈ t))
def restrict (s t : Word) : Word := s.filter fun i => decide (i ∈ t)
def sameAxes (s t : Word) :=
  decide (s.length = t.length) && s.all fun i => decide (i ∈ t)

def verify (cut : Word → Bool) (ground left target w : Word) :=
  sameAxes (minus target left) w &&
    (List.range (w.length+1)).all fun t => cut (restrict ground (left ++ w.take t))

variable {I : Type} [DecidableEq I] {v : View I} {r : Finset I → ℕ} {J S : Finset I}
  {cut : Word → Bool} {y : Word}

def View.ground (v : View I) := v.order.map v.name

theorem View.minus_eq (v : View I) (S J : Finset I) :
    minus (v.key S) (v.key J) = v.key (S \ J) := by
  unfold minus
  unfold View.key
  rw [List.filter_map,List.filter_filter]
  simp [Bool.and_comm,v.name.injective.eq_iff,v.cover]

theorem View.restrict_eq (v : View I) (t : Word) (S : Finset I)
    (h : ∀ i, v.name i ∈ t ↔ i ∈ S) :
    restrict v.ground t = v.key S := by
  simp [restrict,View.key,View.ground,List.filter_map,Function.comp_def,h]

theorem View.prefix (v : View I) (J : Finset I) (w : List I) (t : ℕ) :
    restrict v.ground (v.key J ++ (w.map v.name).take t) = v.key (cutAt J w t) := by
  apply v.restrict_eq
  intro i
  simp only [List.mem_append,v.mem,← List.map_take,List.mem_map_of_injective v.name.injective,
    cutAt,mem_union,List.mem_toFinset]

theorem View.key_nodup (v : View I) (S : Finset I) : (v.key S).Nodup :=
  List.Nodup.map v.name.injective (v.nodup.filter _)

theorem pack (v : View I) (S : Finset I) (y : Word)
    (h : ∀ i ∈ y, i ∈ v.key S) : ∃ w, List.map v.name w = y := by
  induction y with
  | nil => exact ⟨[],rfl⟩
  | cons i l ih =>
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp (h i List.mem_cons_self)
    obtain ⟨w,rfl⟩ := ih (fun _ hm => h _ (List.mem_cons_of_mem _ hm))
    exact ⟨j::w,rfl⟩

theorem covers (v : View I) (S : Finset I) :
    sameAxes (v.key S) y = true ↔ ∃ w : List I, w.Nodup ∧ w.toFinset = S ∧ w.map v.name = y := by
  simp only [sameAxes,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true]
  constructor
  · rintro ⟨hl,ha⟩
    have hp := ((v.key_nodup S).subperm (fun i h => ha i h)).perm_of_length_le hl.ge
    obtain ⟨w,rfl⟩ := pack v S y (fun _ h => hp.mem_iff.mpr h)
    refine ⟨w,List.Nodup.of_map _ (hp.nodup_iff.mp (v.key_nodup _)),?_,rfl⟩
    ext i
    rw [List.mem_toFinset,← List.mem_map_of_injective v.name.injective,← hp.mem_iff,v.mem]
  · rintro ⟨w,hw,rfl,rfl⟩
    refine ⟨by rw [v.length,List.toFinset_card_of_nodup hw,List.length_map],?_⟩
    intro i hi
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hi
    exact List.mem_map_of_mem ((v.mem _ j).mp hi |> List.mem_toFinset.mp)

theorem verify_iff (hj : J ⊆ S) (hc : ∀ A, cut (v.key A) = true ↔ r A ≤ 4) :
    verify cut v.ground (v.key J) (v.key S) y = true ↔
      ∃ w, Walk r 4 J S w ∧ w.map v.name = y := by
  simp only [verify,Bool.and_eq_true,v.minus_eq,covers,List.all_eq_true,List.mem_range,
    Nat.lt_succ_iff]
  constructor
  · rintro ⟨⟨w,hw,he,rfl⟩,ha⟩
    refine ⟨w,⟨hj,hw,he,?_⟩,rfl⟩
    intro t ht
    rw [List.length_map] at ha
    exact (hc _).mp (by rw [← v.prefix]; exact ha t ht)
  · rintro ⟨w,hw,rfl⟩
    refine ⟨⟨w,hw.2.1,hw.2.2.1,rfl⟩,?_⟩
    intro t ht
    rw [v.prefix,hc]
    exact hw.2.2.2 t (by simpa using ht)

end TTOrder.Queue
