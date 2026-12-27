module

public import TTOrder.Clock.Input.Order

/-! The supplied train for §8. The ordinary cores test transitions
between enumerated crossing states. Its order is independent of a packing. -/

@[expose] public section
namespace TTOrder

variable {I : Instance}

namespace Input

open Encode (guards)

theorem between_guards {S : Finset (Axis I)} (hl : start I ⊆ S) (hr : S ⊆ finish I) :
    Separated S := by
  apply Oriented.separated (s := false)
  intro i
  have hg (s : Bool) : (Sum.inr (s, i) : Axis I) ∈ (guards I s).toFinset := by
    rw [List.mem_toFinset, guards, List.mem_ofFn]
    exact ⟨i, rfl⟩
  exact ⟨hl (hg false), fun he => Finset.mem_compl.mp (hr he) (hg true)⟩

/-- Compile the ordinary cores from right to left. A state at the next
cut is reachable exactly when its representative passes the updated prefix. -/
def middle (K : Type) [Field K] (h : Valid3P I) :
    (w : List (Axis I)) → (J : Finset (Axis I)) → start I ⊆ J → Walk width 6 J (finish I) w →
      Program K (w ++ guards I true) (width J) (suffixOK J)
  | [], J, _, hw => by
    have hb := hw.2.2.2 0 (by simp)
    have he : J = finish I := by simpa [cutAt] using hw.last
    subst J
    exact tail K h ⟨width_pos _, by simpa [cutAt] using hb⟩
  | a :: w, J, hl, hw =>
    have hb : width J ≤ 6 := by simpa [cutAt] using hw.2.2.2 0 (by simp)
    have ha : a ∉ J := ((hw.mem a).mp List.mem_cons_self).2
    have hw' : Walk width 6 (insert a J) (finish I) w := by
      simpa [Finset.union_insert] using (walk_split (u := [a]) (v := w) hw).2
    have hl' := hl.trans (Finset.subset_insert a J)
    have hs := between_guards hl' hw'.1
    let next := middle K h w (insert a J) hl' hw'
    Program.step a ⟨width_pos _, hb⟩
      (fun b i => prefixOK (insert a J) (write (rep J i) a b))
      (fun _ _ => unique_next h hs _) next (ordinary_step h a ha hs)

theorem permutation (h : Valid3P I) :
    Walk (fun _ => 0) 0 ∅ Finset.univ (guards I false ++ (body I ++ guards I true)) := by
  have hn (s : Bool) : (guards I s).Nodup := by
    rw [guards, List.nodup_ofFn]
    intro i j he
    exact (Prod.mk.inj (Sum.inr.inj he)).2
  have hl : Walk (fun _ => 0) 0 ∅ (start I) (guards I false) :=
    ⟨Finset.empty_subset _, hn _, by simp [start], fun _ _ => le_rfl⟩
  have hr : Walk (fun _ => 0) 0 (finish I) Finset.univ (guards I true) :=
    ⟨Finset.subset_univ _, hn _, by simp [finish], fun _ _ => le_rfl⟩
  have hw := body_walk h
  have hm : Walk (fun _ => 0) 0 (start I) (finish I) (body I) :=
    ⟨hw.1, hw.2.1, hw.2.2.1, fun _ _ => le_rfl⟩
  exact walk_append hl (walk_append hm hr)

end Input

open Input

/-- Start word, items in ID order, internal clock vertices, terminal word. -/
def inputOrder (I : Instance) : List (Axis I) :=
  Encode.guards I false ++ (body I ++ Encode.guards I true)

def inputProgram (K : Type) [Field K] (h : Valid3P I) :
    Program K (inputOrder I) 1 (fun _ => Accept) :=
  Input.head h (middle K h (body I) (start I) (fun _ => id) (body_walk h))

def inputTT (K : Type) [Field K] (h : Valid3P I) : BinaryTrain K (inputOrder I) 1 :=
  (inputProgram K h).train

theorem eval_inputTT (K : Type) [Field K] (h : Valid3P I) :
    (inputTT K h).eval = gadget K I := by
  funext x
  have hs := (inputProgram K h).spec 0 x
  unfold gadget
  split
  · exact hs.1 (by assumption)
  · exact hs.2 (by assumption)

theorem inputTT_deterministic (K : Type) [Field K] (h : Valid3P I) :
    Deterministic (inputTT K h) := (inputProgram K h).det

theorem inputTT_bounded (K : Type) [Field K] (h : Valid3P I) :
    (inputTT K h).Bounded 6 := (inputProgram K h).bound

theorem inputOrder_fits (K : Type) [Field K] (h : Valid3P I) :
    Fits (gadget K I) 6 (inputOrder I) := by
  have hp := Input.permutation h
  refine ⟨hp.2.1, by simpa [inputOrder] using hp.2.2.1, ?_⟩
  intro t _ ht
  rw [← eval_inputTT K h]
  exact ((inputTT K h).cutRank_le_bond hp.2.1 t).trans ((inputTT_bounded K h) t ht.le).2

/-- The first item's eleventh edge is cut after the first fourteen axes. -/
theorem inputOrder_fourteen (K : Type) [Field K] (h : Valid3P I) :
    14 < (inputOrder I).length ∧ cutRank (gadget K I) ((inputOrder I).take 14).toFinset = 6 := by
  obtain ⟨hl, he⟩ := body_eleven h
  have hg (s : Bool) : (Encode.guards I s).length = 3 := by simp [Encode.guards]
  have hs := (body_walk h).inside hl
  have hc := between_guards hs.1 hs.2
  constructor
  · simp only [inputOrder, List.length_append, hg]; omega
  · have ht : ((inputOrder I).take 14).toFinset = cutAt (start I) (body I) 11 := by
      rw [inputOrder, List.take_append, List.take_of_length_le (by rw [hg]; decide),
        hg, show 14 - 3 = 11 by decide, List.take_append_of_le_length hl, List.toFinset_append]
      rfl
    rw [ht, rank_eq_width K h hc, he]

theorem inputOrder_rank_six (K : Type) [Field K] (h : Valid3P I) :
    ∃ t, 0 < t ∧ t < (inputOrder I).length ∧
      cutRank (gadget K I) ((inputOrder I).take t).toFinset = 6 :=
  ⟨14, by decide, inputOrder_fourteen K h⟩

theorem inputTT_bond_fourteen (K : Type) [Field K] (h : Valid3P I) :
    (inputTT K h).bond 14 = 6 := by
  obtain ⟨ht, hr⟩ := inputOrder_fourteen K h
  have hb := (inputTT K h).cutRank_le_bond (inputOrder_fits K h).1 14
  rw [eval_inputTT K h, hr] at hb
  exact le_antisymm ((inputTT_bounded K h) 14 ht.le).2 hb

end TTOrder
