module

public import TTOrder.Clock.Central

/-! Prefix cuts in the order obtained from a packing. A clock position counts
internal vertices only. An item count includes both ends of its own path. -/

@[expose] public section
namespace TTOrder.Encode

variable {I : Instance}

/-- The same cut works over every field. -/
def Good (S : Finset (Axis I)) : Prop :=
  ∀ (K : Type) [Field K], cutRank (gadget K I) S ≤ 5

def owner : Axis I → Vertex I
  | .inl v => .inl v
  | .inr (s, _) => .inr s

def count (p : ℕ) (u : Item I → ℕ) : Track I → ℕ
  | none => p + 1
  | some i => u i

/-- Read the first p internal clock vertices and u i vertices of each item.
The left endpoint contributes one vertex, represented by three axes. -/
def node (p : ℕ) (u : Item I → ℕ) : Finset (Axis I) :=
  Finset.univ.filter fun a => vertexPos (owner a) < count p u (vertexTrack (owner a))

variable {p : ℕ} {u : Item I → ℕ}

theorem mem_node (a : Axis I) :
    a ∈ node p u ↔ vertexPos (owner a) < count p u (vertexTrack (owner a)) := by
  simp [node]

theorem separated (hp : p < clockSteps I) (u : Item I → ℕ) : Separated (node p u) := by
  apply Oriented.separated (s := false)
  intro j
  simp [mem_node, owner, vertexTrack, vertexPos, count, hp]

theorem side (v : Vertex I) :
    vertexSide (node p u) v = decide (vertexPos v < count p u (vertexTrack v)) := by
  cases v <;> simp [vertexSide, axisSide, mem_node, owner]

theorem crossing {c : Color} (e : Edge I c) :
    Crosses (node p u) e ↔ e.val.2.val + 1 = count p u e.val.1 := by
  simp only [Crosses, edgeEnd, stepEnd, side, vertexTrack_at, vertexPos_at,
    Bool.toNat_false, Bool.toNat_true, Nat.add_zero]
  by_cases hx : e.val.2.val < count p u e.val.1
  · simp [hx]; omega
  · simp [hx]; omega

/-- At most one step of each path crosses. To certify width five, specify
at most two colors and the unique possible path for each such color. -/
theorem good_of_tracks (h : Valid3P I) (hp : p < clockSteps I)
    (C : Finset Color) (hC : C.card ≤ 2) (f : Color → Track I)
    (ht : ∀ (c : Color) (e : Edge I c), Crosses (node p u) e →
      c ∈ C ∧ e.val.1 = f c) : Good (node p u) := by
  have hle (c : Color) : crossCount (node p u) c ≤ if c ∈ C then 1 else 0 := by
    split
    · apply Fintype.card_le_one_iff_subsingleton.mpr
      constructor
      rintro ⟨⟨⟨t, x⟩, hx⟩, ha⟩ ⟨⟨⟨s, y⟩, hy⟩, hb⟩
      have he : t = s := (ht c _ ha).2.trans (ht c _ hb).2.symm
      subst s
      have hxy : x = y := Fin.ext (Nat.succ.inj
        (((crossing _).mp ha).trans ((crossing _).mp hb).symm))
      subst y
      rfl
    · rename_i hn
      exact (Fintype.card_eq_zero_iff.mpr
        ⟨fun e : Crossing (node p u) c => hn (ht c _ e.property).1⟩).le
  have hone (c : Color) : crossCount (node p u) c ≤ 1 :=
    (hle c).trans (by split <;> decide)
  intro K _
  apply (rank_separated_le_five K h _ (separated hp u)).mpr
  refine ⟨hone _, hone _, hone _, ?_⟩
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun c _ => hle c)
  rw [Fin.sum_univ_three, ← Finset.card_filter, Finset.filter_mem_eq_inter, Finset.univ_inter] at hsum
  exact hsum.trans hC

/-- Counts for a set of completed items with all other items untouched. -/
def closed (D : Finset (Item I)) (i : Item I) : ℕ :=
  if i ∈ D then 4 * I.a i + 18 else 0

/-- Counts while reading the next item. -/
def opened (D : Finset (Item I)) (i : Item I) (k : ℕ) (j : Item I) : ℕ :=
  if j = i then k else closed D j

variable {D : Finset (Item I)} {i : Item I} {k : ℕ}

theorem closed_no_cross (D : Finset (Item I)) (j : Item I)
    (x : Fin (steps I (some j))) : x.val + 1 ≠ closed D j := by
  have hx : x.val < 4 * I.a j + 17 := x.isLt
  unfold closed
  split <;> omega

/-- Between items even the double step of a separator is allowed. -/
theorem good_closed (h : Valid3P I) (D : Finset (Item I)) (hp : p < clockSteps I) :
    Good (node p (closed D)) := by
  refine good_of_tracks h hp (clockSlot I.B p) ?_ (fun _ => none) ?_
  · unfold clockSlot
    split
    · exact (Finset.card_pair (by decide)).le
    · simp
  · rintro c ⟨⟨_ | j, x⟩, hx⟩ he
    · have he' : x.val + 1 = p + 1 := (crossing _).mp he
      exact ⟨Nat.succ.inj he' ▸ (show c ∈ clockSlot I.B x.val from hx), rfl⟩
    · exact (closed_no_cross D j x ((crossing _).mp he)).elim

/-- Inside a bin, the single clock color and the current item color differ. -/
theorem good_opened (h : Valid3P I) (D : Finset (Item I)) (hp : p < clockSteps I)
    {d : Color} (hd : clockSlot I.B p = {d}) (hne : itemColor (I.a i) k ≠ d) :
    Good (node p (opened D i k)) := by
  let a := itemColor (I.a i) k
  refine good_of_tracks h hp {a, d} (Finset.card_pair hne).le
    (fun c => if c = a then some i else none) ?_
  rintro c ⟨⟨_ | j, x⟩, hx⟩ he
  · have he' : x.val + 1 = p + 1 := (crossing _).mp he
    change c ∈ clockSlot I.B x.val at hx
    rw [Nat.succ.inj he', hd, Finset.mem_singleton] at hx
    subst c
    exact ⟨Finset.mem_insert_of_mem (Finset.mem_singleton_self _), (ite_eq_right hne.symm).symm⟩
  · have he' : x.val + 1 = opened D i k j := (crossing _).mp he
    by_cases hj : j = i
    · subst j
      simp only [opened, ite_true] at he'
      change c ∈ ({itemColor (I.a i) (x.val + 1)} : Finset Color) at hx
      rw [he', Finset.mem_singleton] at hx
      have hca : c = a := hx
      exact ⟨Finset.mem_insert.mpr (.inl hca), (ite_eq_left hca).symm⟩
    · rw [opened, ite_eq_right hj] at he'
      exact (closed_no_cross D j x he').elim

end TTOrder.Encode
