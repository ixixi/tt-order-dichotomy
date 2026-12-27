module

public import TTOrder.Clock.Encode.Bin

/-! Construct a width-five order from a packing, over every field. -/

@[expose] public section
namespace TTOrder

variable {I : Instance}

namespace Encode

/-- There is no open item when the two parallel edges are exposed.
Both steps read actual internal clock vertices. -/
def separator (h : Valid3P I) (D : Finset (Item I)) (j : Bin I) (hj : j.val + 1 < I.m) :
    Path (node (position j I.B 0) (closed D))
      (node (position (I := I) ⟨j.val + 1, hj⟩ 0 0) (closed D)) :=
  let p := position j I.B 0
  have he : p + 1 + 1 = position (I := I) ⟨j.val + 1, hj⟩ 0 0 := by
    simp only [p, position, Nat.succ_mul]
    unfold clockPeriod
    omega
  have h₂ : p + 1 + 1 < clockSteps I := by rw [he]; apply position_lt h; omega
  have h₁ : p + 1 < clockSteps I := by omega
  have h₀ : p < clockSteps I := by omega
  let v := Path.clock h₁ (good_closed h D h₀) (good_closed h D h₁)
  let w := Path.clock h₂ (good_closed h D h₁) (good_closed h D h₂)
  (v.append w).cast rfl (by rw [he])

variable {b : Item I → Bin I}

/-- Read up to and including bin j. A separator is put before each new bin. -/
def throughBin (h : Valid3P I) (hp : Packing I b) :
    (j : ℕ) → (hj : j < I.m) →
    Path (node 0 (closed (I := I) ∅))
      (node (position (I := I) ⟨j, hj⟩ I.B 0) (closed (earlier b (j+1))))
  | 0, hj => (readBin b h hp ⟨0, hj⟩).cast (by simp [position, earlier]) rfl
  | j+1, hj =>
    have hj' : j < I.m := by omega
    let u := throughBin h hp j hj'
    let v := separator h (earlier b (j+1)) ⟨j, hj'⟩ hj
    (u.append v).append (readBin b h hp ⟨j+1, hj⟩)

theorem finish_position (h : Valid3P I) (j : Bin I) (hj : j.val + 1 = I.m) :
    position j I.B 0 = clockSteps I - 1 := by
  have he := clockSteps_succ h
  rw [← hj, Nat.succ_mul] at he
  unfold position
  unfold clockPeriod at *
  omega

def fullPath (h : Valid3P I) (hp : Packing I b) :
    Path (I := I) ∅ Finset.univ :=
  have hm := h.1
  let j : Bin I := ⟨I.m - 1, by omega⟩
  have hj : j.val + 1 = I.m := by simp [j]; omega
  have hall : earlier b (j.val + 1) = Finset.univ := by
    rw [hj]
    ext i
    simp [earlier]
  let u := (throughBin h hp j.val j.isLt).cast rfl
    (show node (position j I.B 0) (closed (earlier b (j.val + 1))) =
      node (clockSteps I - 1) (closed (I := I) Finset.univ) by rw [finish_position h j hj, hall])
  ((first h).append u).append (last h)

/-- A single field-independent axis list, computed from the packing. -/
def order (h : Valid3P I) (hp : Packing I b) : List (Axis I) :=
  (fullPath h hp).word

theorem order_fits (K : Type) [Field K] (h : Valid3P I) (hp : Packing I b) :
    Fits (gadget K I) 5 (order h hp) :=
  (walk_univ_iff _ (by decide)).mp ((fullPath h hp).walk K)

end Encode

/-- The constructive direction of the packing equivalence in §8. -/
theorem order_of_packing (K : Type) [Field K] (h : Valid3P I)
    {b : Item I → Bin I} (hp : Packing I b) : HasOrder (gadget K I) 5 :=
  ⟨Encode.order h hp, Encode.order_fits K h hp⟩

end TTOrder
