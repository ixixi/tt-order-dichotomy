module

public import TTOrder.Clock.Input.Size
public import TTOrder.Clock.Encode.Item

/-! The input order reads the items in ID order and all internal clock
vertices afterwards. No packing is used. -/

@[expose] public section
namespace TTOrder.Input

open Encode

variable {I : Instance} {n : ℕ} {D : Finset (Item I)} {i : Item I}

def itemWord (i : Item I) : List (Axis I) :=
  List.ofFn fun p : Fin (4 * I.a i + 18) => .inl (.inr ⟨i, p⟩)

def clockWord (I : Instance) : List (Axis I) :=
  List.ofFn fun p : Fin (clockSteps I - 1) => .inl (.inl p)

def body (I : Instance) := (List.finRange (3 * I.m)).flatMap (itemWord (I := I)) ++ clockWord I

theorem line (A : ℕ → Finset (Axis I)) (f : Fin n → Axis I) (hf : Function.Injective f)
    (hb : ∀ t ≤ n, width (A t) ≤ 6)
    (he : ∀ p : Fin n, f p ∉ A p.val ∧ A (p.val + 1) = insert (f p) (A p.val)) :
    Walk width 6 (A 0) (A n) (List.ofFn f) ∧
      ∀ t ≤ n, cutAt (A 0) (List.ofFn f) t = A t := by
  have hc (t : ℕ) (ht : t ≤ n) : cutAt (A 0) (List.ofFn f) t = A t := by
    induction t with
    | zero => simp [cutAt]
    | succ t ih =>
      have hl : t < (List.ofFn f).length := by simpa using ht
      rw [prefix_succ hl, ih (by omega), List.getElem_ofFn]
      exact (he ⟨t, ht⟩).2.symm
  have hu := hc n le_rfl
  rw [cutAt, List.take_of_length_le (by simp)] at hu
  refine ⟨⟨hu ▸ Finset.subset_union_left, List.nodup_ofFn.mpr hf, ?_, ?_⟩, hc⟩
  · rw [← hu]
    ext a
    simp only [List.mem_toFinset, Finset.mem_sdiff, Finset.mem_union]
    refine ⟨fun ha => ⟨.inr ha, ?_⟩, fun ha => ha.1.resolve_left ha.2⟩
    obtain ⟨p, rfl⟩ := List.mem_ofFn.mp ha
    intro ha'
    exact (he p).1 ((hc p.val p.isLt.le) ▸ Finset.mem_union_left _ ha')
  · intro t ht
    rw [List.length_ofFn] at ht
    rw [hc t ht]
    exact hb _ ht

theorem item_line (h : Valid3P I) (hi : i ∉ D) :
    Walk width 6 (node 0 (closed D)) (node 0 (closed (insert i D))) (itemWord i) ∧
      width (cutAt (node 0 (closed D)) (itemWord i) 11) = 6 := by
  let A := fun k => node 0 (opened D i k)
  let f := fun p : Fin (4 * I.a i + 18) => (Sum.inl (.inr ⟨i, p⟩) : Axis I)
  have he (p : Fin (4 * I.a i + 18)) :
      f p ∉ A p.val ∧ A (p.val + 1) = insert (f p) (A p.val) := by
    constructor
    · simp [A, f, mem_node, owner, vertexTrack, vertexPos, count, opened]
    · ext a
      rcases a with (x | ⟨j, y⟩) | ⟨s, z⟩
      · simp [A, f, mem_node, owner, vertexTrack, vertexPos, count]
      · by_cases hj : j = i
        · subst j
          simp [A, f, mem_node, owner, vertexTrack, vertexPos, count, opened, Fin.ext_iff]
          omega
        · simp [A, f, mem_node, owner, vertexTrack, vertexPos, count, opened, hj]
      · cases s <;> simp [A, f, mem_node, owner, vertexTrack, vertexPos, count]
  have hf : Function.Injective f := by intro p q he; simpa [f] using he
  obtain ⟨hw, hc⟩ := line A f hf (fun t _ => item_bound h D i t) he
  have hx := hc 11 (by omega)
  simp only [A, opened_zero hi, opened_full] at hw hx
  refine ⟨hw, ?_⟩
  unfold itemWord
  rw [hx]
  exact collision h D (itemColor_eleven (h.2.2.1 i).1)

theorem items_walk (h : Valid3P I) (L : List (Item I)) (hn : L.Nodup) (hd : ∀ i ∈ L, i ∉ D) :
    Walk width 6 (node 0 (closed D)) (node 0 (closed (D ∪ L.toFinset))) (L.flatMap itemWord) := by
  induction L generalizing D with
  | nil =>
    have hp : 0 < clockSteps I := by have := clockSteps_ge h; omega
    simpa [Walk, cutAt] using closed_bound h D hp
  | cons i L ih =>
    obtain ⟨hi, hn'⟩ := List.nodup_cons.mp hn
    have hd' : ∀ j ∈ L, j ∉ insert i D := by
      intro j hj hm
      rcases Finset.mem_insert.mp hm with rfl | hm'
      · exact hi hj
      · exact hd _ (List.mem_cons_of_mem _ hj) hm'
    rw [List.flatMap_cons, List.toFinset_cons, Finset.union_insert, ← Finset.insert_union]
    exact walk_append (item_line h (hd _ List.mem_cons_self)).1 (ih hn' hd')

theorem clock_walk (h : Valid3P I) :
    Walk width 6 (node 0 (closed (I := I) Finset.univ))
      (node (clockSteps I - 1) (closed Finset.univ)) (clockWord I) := by
  let A := fun p => node p (closed (I := I) Finset.univ)
  let f := fun p : Fin (clockSteps I - 1) => (Sum.inl (.inl p) : Axis I)
  have hm := clockSteps_ge h
  have he (p : Fin (clockSteps I - 1)) :
      f p ∉ A p.val ∧ A (p.val + 1) = insert (f p) (A p.val) := by
    constructor
    · simp [A, f, mem_node, owner, vertexTrack, vertexPos, count]
    · ext a
      rcases a with (x | ⟨j, y⟩) | ⟨s, z⟩
      · simp [A, f, mem_node, owner, vertexTrack, vertexPos, count, Fin.ext_iff]
        omega
      · simp [A, f, mem_node, owner, vertexTrack, vertexPos, count]
      · cases s <;> simp [A, f, mem_node, owner, vertexTrack, vertexPos, count]; omega
  have hf : Function.Injective f := by intro p q he; simpa [f] using he
  exact (line A f hf (fun _ ht => closed_bound h _ (by omega)) he).1

theorem body_walk (h : Valid3P I) : Walk width 6 (start I) (finish I) (body I) := by
  have hi := items_walk h (D := ∅) _ (List.nodup_finRange _) (by simp)
  rw [List.toFinset_finRange, Finset.empty_union] at hi
  rw [start, finish, ← node_start h, ← node_finish h]
  exact walk_append hi (clock_walk h)

theorem body_eleven (h : Valid3P I) :
    11 ≤ (body I).length ∧ width (cutAt (start I) (body I) 11) = 6 := by
  have hm := h.1
  have hn : List.finRange (3 * I.m) ≠ [] := by
    intro he
    have := congrArg List.length he
    simp at this
    omega
  unfold body
  cases hl : List.finRange (3 * I.m) with
  | nil => contradiction
  | cons i L =>
    rw [List.flatMap_cons, List.append_assoc]
    have hi : 11 ≤ (itemWord (I := I) i).length := by simp [itemWord]
    constructor
    · rw [List.length_append]; omega
    · rw [cutAt, List.take_append_of_le_length hi, start, ← node_start h]
      exact (item_line h (D := ∅) (i := i) (by simp)).2

end TTOrder.Input
