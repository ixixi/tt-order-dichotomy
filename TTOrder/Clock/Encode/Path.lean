module

public import TTOrder.Clock.Encode.Cut

/-! Words with width-five certificates, concatenated at common cuts.
The words, including the intermediate clock steps, are independent of the field. -/

@[expose] public section
namespace TTOrder.Encode

variable {I : Instance}

structure Path (J S : Finset (Axis I)) where
  word : List (Axis I)
  walk : ∀ (K : Type) [Field K], Walk (cutRank (gadget K I)) 5 J S word

namespace Path

variable {J S Y J' S' : Finset (Axis I)}

def cast (u : Path J S) (hl : J = J') (hr : S = S') : Path J' S' where
  word := u.word
  walk K _ := by rw [← hl, ← hr]; exact u.walk K

def append (u : Path J Y) (v : Path Y S) : Path J S where
  word := u.word ++ v.word
  walk K _ := walk_append (u.walk K) (v.walk K)

def nil (h : Good S) : Path S S where
  word := []
  walk K _ := by simp [Walk, cutAt, h K]

def single (x : Axis I) (hx : x ∉ J) (he : S = insert x J)
    (hl : Good J) (hr : Good S) : Path J S where
  word := [x]
  walk K _ := by
    refine ⟨he ▸ Finset.subset_insert _ _, by simp, ?_, ?_⟩
    · ext a
      by_cases ha : a = x
      · simp [ha, he, hx]
      · simp [ha, he]
    · intro t _
      cases t with
      | zero => simpa [cutAt] using hl K
      | succ t => simpa [cutAt, he] using hr K

variable {p k : ℕ} {u : Item I → ℕ} {D : Finset (Item I)} {i : Item I}

def clock (hp : p + 1 < clockSteps I)
    (hl : Good (node p u)) (hr : Good (node (p+1) u)) :
    Path (node p u) (node (p+1) u) :=
  single (.inl (.inl ⟨p, by omega⟩))
    (by simp [mem_node, owner, vertexTrack, vertexPos, count])
    (by
      ext a
      rcases a with (x | ⟨j, y⟩) | ⟨s, z⟩
      · simp [mem_node, owner, vertexTrack, vertexPos, count, Fin.ext_iff]
        omega
      · simp [mem_node, owner, vertexTrack, vertexPos, count]
      · cases s <;> simp [mem_node, owner, vertexTrack, vertexPos, count]; omega)
    hl hr

def item (hk : k < 4 * I.a i + 18)
    (hl : Good (node p (opened D i k))) (hr : Good (node p (opened D i (k+1)))) :
    Path (node p (opened D i k)) (node p (opened D i (k+1))) :=
  single (.inl (.inr ⟨i, ⟨k, hk⟩⟩))
    (by simp [mem_node, owner, vertexTrack, vertexPos, count, opened])
    (by
      ext a
      rcases a with (x | ⟨j, y⟩) | ⟨s, z⟩
      · simp [mem_node, owner, vertexTrack, vertexPos, count]
      · by_cases hj : j = i
        · subst j
          simp [mem_node, owner, vertexTrack, vertexPos, count, opened, Fin.ext_iff]
          omega
        · simp [mem_node, owner, vertexTrack, vertexPos, count, opened, hj]
      · cases s <;> simp [mem_node, owner, vertexTrack, vertexPos, count])
    hl hr

end Path

def guards (I : Instance) (s : Bool) : List (Axis I) :=
  List.ofFn fun i : Fin 3 => .inr (s, i)

theorem good_small (S : Finset (Axis I)) (hs : S.card ≤ 2) : Good S := by
  intro K _
  refine (flatten (gadget K I) S).rank_le_card_height.trans ?_
  change Fintype.card (↥S → Fin 2) ≤ 5
  rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_coe]
  exact (Nat.pow_le_pow_right (by decide : 0 < 2) hs).trans (by decide)

/-- Proper cuts in the first endpoint have at most four rows. -/
def guardPath (s : Bool) (h : Good (guards I s).toFinset) :
    Path ∅ (guards I s).toFinset where
  word := guards I s
  walk K _ := by
    refine ⟨Finset.empty_subset _, List.nodup_ofFn.mpr ?_, by simp, ?_⟩
    · intro i j he
      exact (Prod.mk.inj (Sum.inr.inj he)).2
    · intro t ht
      rw [cutAt, Finset.empty_union]
      rcases ht.eq_or_lt with rfl | hlt
      · rw [List.take_length]
        exact h K
      · refine good_small _ ((List.toFinset_card_le _).trans ?_) K
        simp [guards] at hlt ⊢
        omega

theorem node_start (h : Valid3P I) :
    node 0 (closed (I := I) ∅) = (guards I false).toFinset := by
  have := clockSteps_ge h
  ext a
  rcases a with (x | ⟨j, y⟩) | ⟨s, z⟩
  · simp [mem_node, owner, vertexTrack, vertexPos, count, guards]
  · simp [mem_node, owner, vertexTrack, vertexPos, count, closed, guards]
  · cases s <;> simp [mem_node, owner, vertexTrack, vertexPos, count, guards] <;> omega

theorem node_finish (h : Valid3P I) :
    node (clockSteps I - 1) (closed (I := I) Finset.univ) = (guards I true).toFinsetᶜ := by
  have := clockSteps_ge h
  ext a
  rcases a with (x | ⟨j, y⟩) | ⟨s, z⟩
  · simp [mem_node, owner, vertexTrack, vertexPos, count, guards]
  · simp [mem_node, owner, vertexTrack, vertexPos, count, closed, guards]
  · cases s <;> simp [mem_node, owner, vertexTrack, vertexPos, count, guards]; omega

def first (h : Valid3P I) : Path ∅ (node 0 (closed (I := I) ∅)) :=
  (guardPath false (I := I) (by
    rw [← node_start h]
    exact good_closed h _ (by have := clockSteps_ge h; omega))).cast rfl (node_start h).symm

/-- The last three axes are read in reverse bit order. -/
def last (h : Valid3P I) :
    Path (node (clockSteps I - 1) (closed (I := I) Finset.univ)) Finset.univ where
  word := (guards I true).reverse
  walk K _ := by
    have hgood : Good (guards I true).toFinset := by
      intro F _
      rw [← cutRank_compl, ← node_finish h]
      exact good_closed h _ (by have := clockSteps_ge h; omega) F
    rw [node_finish h]
    simpa [guardPath] using walk_reverse ((guardPath true hgood).walk K) (cutRank_compl _)

end TTOrder.Encode
