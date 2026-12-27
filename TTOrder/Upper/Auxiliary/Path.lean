module

public import TTOrder.Upper.Auxiliary.Endpoints
public import TTOrder.Upper.HighTensor

/-! Transport words to and from the physical axes. The high-interval
solver checks all cuts of the returned order, including its endpoints. -/

@[expose] public section
namespace TTOrder.Auxiliary

open Product.Placement Finset

variable {I K : Type} [DecidableEq I] {B : Finset I}

def decode (w : List (Axis I)) : List I := w.filterMap Option.join

theorem map_decode {r : Finset (Axis I) → ℕ} {w : List (Axis I)}
    (h : Walk r 4 start (cut B) w) : (decode w).map axis = w := by
  rw [decode,List.map_filterMap]
  refine (List.filterMap_congr (g := some) rfl ?_).trans List.filterMap_some
  intro a ha
  have hm : a ∈ B.image axis := by
    rw [← diff,← h.2.2.1]
    exact List.mem_toFinset.mpr ha
  obtain ⟨i,_,rfl⟩ := mem_image.mp hm
  rfl

theorem walk_iff {r : Finset (Axis I) → ℕ} {s : Finset I → ℕ}
    (he : ∀ Q, r (cut Q) = s Q) (w : List I) :
    Walk r 4 start (cut B) (w.map axis) ↔ Walk s 4 ∅ B w := by
  have h (Q : Finset I) : start ∪ Q.image axis = cut Q := by simp [start,cut]
  simp only [Walk,start_subset,empty_subset,true_and,List.nodup_map_iff axis_injective,
    List.toFinset_map,diff,sdiff_empty,(image_injective axis_injective).eq_iff,List.length_map,
    cutAt,empty_union,← List.map_take,h,he]

variable [Fintype I] [Field K] {n : I → ℕ}

/-- Use a fixed enumeration and retain the original decidable equality
so the cut queries use precisely the tensor ranks above. -/
noncomputable abbrev order (I : Type) [DecidableEq I] [Fintype I] : LinearOrder (Axis I) :=
  let e := Fintype.equivFin (Axis I)
  let o := LinearOrder.lift' e e.injective
  { o with
    toDecidableEq := inferInstance
    compare_eq_compareOfLessAndEq := by
      intro a b
      have h := o.compare_eq_compareOfLessAndEq a b
      rw [Subsingleton.elim o.toDecidableEq (inferInstance : DecidableEq (Axis I))] at h
      exact h }

noncomputable def query (B : Finset I) : High.Query (Axis I) (Option (List (Axis I))) :=
  letI : LinearOrder (Axis I) := order I
  High.solver start (cut B)

noncomputable def search (f : Labels n → Mat K) (B : Finset I) : Option (List I) :=
  ((query B).run (cutRank (tensor f))).map decode

theorem solve (f : Labels n → Mat K) (B : Finset I) (s : Finset I → ℕ)
    (hf : f (fun _ => none) = 1) (he : ∀ Q, cutRank (tensor f) (cut Q) = s Q) :
    (∀ w, search f B = some w → Walk s 4 ∅ B w) ∧
    (search f B = none ↔ ¬ Reach s 4 ∅ B) ∧
    (query B).tests (cutRank (tensor f)) ≤ B.card ^ 4 + 1 := by
  let : LinearOrder (Axis I) := order I
  have h : 3 ≤ partialRank (tensor f) start (cut B)ᶜ := (partial_eq hf B).ge
  obtain ⟨sound,fail,cost⟩ := solve_high_tensor (T := tensor f) (RingHom.id K) h
  have good (w) (hw : search f B = some w) : Walk s 4 ∅ B w := by
    obtain ⟨u,hu,rfl⟩ := Option.map_eq_some_iff.mp hw
    have h' := sound u hu
    rw [← walk_iff he,map_decode h']
    exact h'
  refine ⟨good,⟨?_,?_⟩,?_⟩
  · intro hn
    rintro ⟨w,hw⟩
    exact fail.mp (Option.map_eq_none_iff.mp hn) ⟨_,(walk_iff he w).mpr hw⟩
  · intro hn
    cases hu : search f B with
    | none => rfl
    | some w => exact (hn ⟨_,good w hu⟩).elim
  rw [← diff_card B]
  exact cost

end TTOrder.Auxiliary
