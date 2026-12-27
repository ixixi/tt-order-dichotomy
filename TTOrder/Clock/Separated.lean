module

public import TTOrder.Clock.Guard
public import TTOrder.ClockBudget

/-! Separated endpoints, §8. A crossing edge is recorded by the bit at
its earlier vertex in the path. Both halves of the cut determine this bit,
using the involution on neutral edges when necessary. -/

@[expose] public section
namespace TTOrder

variable {I : Instance}

/-- True marks the row side of the cut. -/
def axisSide (S : Finset (Axis I)) (a : Axis I) : Bool := decide (a ∈ S)

def vertexSide (S : Finset (Axis I)) : Vertex I → Bool
  | .inl v => axisSide S (.inl v)
  | .inr s => axisSide S (.inr (s, 0))

/-- Either orientation is allowed. -/
structure Separated (S : Finset (Axis I)) : Prop where
  whole : ∀ s i, axisSide S (.inr (s, i)) = vertexSide S (.inr s)
  opposite : vertexSide S (.inr false) ≠ vertexSide S (.inr true)

def Crosses (S : Finset (Axis I)) {c : Color} (e : Edge I c) : Prop :=
  vertexSide S (edgeEnd (e, false)) ≠ vertexSide S (edgeEnd (e, true))

instance (S : Finset (Axis I)) {c : Color} (e : Edge I c) : Decidable (Crosses S e) := by
  unfold Crosses
  infer_instance

abbrev Crossing (S : Finset (Axis I)) (c : Color) := {e : Edge I c // Crosses S e}

def crossCount (S : Finset (Axis I)) (c : Color) := Fintype.card (Crossing S c)

namespace Separated

abbrev State (S : Finset (Axis I)) := Σ c : Color, Crossing S c → Bit

theorem card_state (S : Finset (Axis I)) :
    Fintype.card (State S) = sectorCost (crossCount S 0) (crossCount S 1) (crossCount S neutral) := by
  rw [Fintype.card_sigma, Fin.sum_univ_three]
  simp only [Bit, Fintype.card_fun, Fintype.card_fin, sectorCost, crossCount, neutral]

variable {S : Finset (Axis I)} {x y z : Bits I} {c : Color} {d : Bool}

private theorem one_side {a b : Bool} (h : a ≠ b) (d : Bool) : a = d ∨ b = d := by
  cases a <;> cases b <;> cases d <;> simp_all

/-- Two assignments agree on the designated side. -/
def Agree (S : Finset (Axis I)) (d : Bool) (x y : Bits I) : Prop :=
  ∀ a, axisSide S a = d → x a = y a

theorem Agree.symm (h : Agree S d x y) : Agree S d y x :=
  fun a ha => (h a ha).symm

theorem Agree.trans (h : Agree S d x y) (h' : Agree S d y z) : Agree S d x z :=
  fun a ha => (h a ha).trans (h' a ha)

theorem Agree.label (h : Agree S d x y) (hs : Separated S)
    (s : Bool) (he : vertexSide S (.inr s) = d) : endpointLabel x s = endpointLabel y s :=
  congrArg guardCode (funext fun i => h _ ((hs.whole s i).trans he))

theorem Agree.bit (h : Agree S d x y) (hs : Separated S)
    (v : Vertex I) (hv : vertexSide S v = d) : vertexBit x v = vertexBit y v := by
  cases v with
  | inl v => exact h (.inl v) hv
  | inr s => exact congrArg guardBit (h.label hs s hv)

/-- A full solution realizes a state when its recorded bits coincide
with the bits at the initial vertices of the crossing edges. -/
def Realizes (S : Finset (Axis I)) (x : Bits I) (q : State S) : Prop :=
  Sector q.1 x ∧ ∀ e : Crossing S q.1, vertexBit x (edgeEnd (e.val, false)) = q.2 e

/-- Each side separately checks for an extension with a specified state.
This is only a relation used in the rank proof. -/
def Trace (S : Finset (Axis I)) (d : Bool) (x : Bits I) (q : State S) : Prop :=
  ∃ y, Agree S d x y ∧ Realizes S y q

theorem Agree.trace_iff (h : Agree S d x y) (q : State S) :
    Trace S d x q ↔ Trace S d y q := by
  constructor
  · rintro ⟨z, hz, hr⟩
    exact ⟨z, h.symm.trans hz, hr⟩
  · rintro ⟨z, hz, hr⟩
    exact ⟨z, h.trans hz, hr⟩

theorem trace_unique (hs : Separated S) (d : Bool) (x : Bits I) (q q' : State S) :
    Trace S d x q → Trace S d x q' → q = q' := by
  obtain ⟨c, u⟩ := q
  obtain ⟨c', u'⟩ := q'
  rintro ⟨y, hy, hyc, hyu⟩ ⟨z, hz, hzc, hzu⟩
  have ha := hy.symm.trans hz
  obtain ⟨s, he⟩ : ∃ s, vertexSide S (.inr s) = d := by
    rcases one_side hs.opposite d with h | h
    · exact ⟨false, h⟩
    · exact ⟨true, h⟩
  have hc : c = c' := (hyc.1 s).symm.trans
    ((congrArg guardColor (ha.label hs s he)).trans (hzc.1 s))
  subst c'
  dsimp only at hyu hzu hyc hzc
  have hu : u = u' := by
    funext e
    rw [← hyu e, ← hzu e]
    rcases one_side e.property d with h | h
    · exact ha.bit hs _ h
    · have hbit := ha.bit hs _ h
      rw [hyc.2.1, hzc.2.1] at hbit
      have ht := congrArg (partnerBit c) hbit
      simpa only [partnerBit_twice] using ht
  rw [hu]

/-- Joining witnesses for the same state satisfies every edge, including
edges that are wholly inside one side. -/
theorem paste (hs : Separated S) (q : State S) (ht : ∀ d, Trace S d x q) :
    Sector q.1 x := by
  choose y ha hr using ht
  have hv (v : Vertex I) : vertexBit x v = vertexBit (y (vertexSide S v)) v :=
    (ha _).bit hs v rfl
  refine ⟨?_, ?_, ?_⟩
  · intro s
    rw [(ha (vertexSide S (.inr s))).label hs s rfl]
    exact (hr _).1.1 s
  · intro e
    rw [hv, hv (edgeEnd (e, false)), (hr _).1.2.1]
    by_cases he : Crosses S e
    · rw [(hr _).2 ⟨e, he⟩, (hr _).2 ⟨e, he⟩]
    · unfold Crosses at he
      rw [not_not.mp he]
  · intro v h
    rw [ha (axisSide S (.inl v)) (.inl v) rfl]
    exact (hr _).1.2.2 v h

theorem sector_iff_traces (hs : Separated S) (x : Bits I) :
    (∃ c, Sector c x) ↔ ∃ q, Trace S true x q ∧ Trace S false x q := by
  constructor
  · rintro ⟨c, hc⟩
    let q : State S := ⟨c, fun e => vertexBit x (edgeEnd (e.val, false))⟩
    have ht (d : Bool) : Trace S d x q :=
      ⟨x, fun _ _ => rfl, hc, fun _ => rfl⟩
    exact ⟨q, ht true, ht false⟩
  · rintro ⟨q, hl, hr⟩
    exact ⟨q.1, paste hs q (by rintro (_ | _); exact hr; exact hl)⟩

/-- Turn a proposed bit at each vertex into actual physical axis values.
Only the zero sector needs to recover an endpoint bit. -/
def encodeVertices (c : Color) (v : Vertex I → Bit) : Bits I
  | .inl a => v (.inl a)
  | .inr (s, i) => guardRep (guardLabel c (v (.inr s))) 0 i

theorem encodeVertices_label (c : Color) (v : Vertex I → Bit) (s : Bool) :
    endpointLabel (encodeVertices c v) s = guardLabel c (v (.inr s)) :=
  guardCode_rep _ 0

theorem encodeVertices_edge (h : Valid3P I) (v : Vertex I → Bit) (e : Edge I c × Bool) :
    vertexBit (encodeVertices c v) (edgeEnd e) = v (edgeEnd e) := by
  have hm : Matched I c (edgeEnd e) := ⟨e, rfl⟩
  generalize edgeEnd e = a at hm ⊢
  cases a with
  | inl a => rfl
  | inr s =>
    have hc := (matched_endpoint_iff h c s).mp hm
    rw [hc, vertexBit, encodeVertices_label, guardBit_label]

/-- Extend arbitrary prescribed bits on a matching. All edges are
independent, and unmatched vertices use the prescribed constant in
each numbered sector. -/
theorem realize_edges (h : Valid3P I) (c : Color) (u : Edge I c → Bit) :
    ∃ x : Bits I, Sector c x ∧ ∀ e, vertexBit x (edgeEnd (e, false)) = u e := by
  let g := fun z : Edge I c × Bool => if z.2 then partnerBit c (u z.1) else u z.1
  let f := fun _ : Vertex I => if c = 1 then (1 : Bit) else 0
  let v := Function.extend edgeEnd g f
  have hv (z : Edge I c × Bool) : v (edgeEnd z) = g z :=
    (colors_matching I c).extend_apply g f z
  refine ⟨encodeVertices c v, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro s
    rw [encodeVertices_label, guardColor_label]
  · intro e
    rw [encodeVertices_edge h, encodeVertices_edge h, hv, hv]
    rfl
  · intro a ha
    change c = neutral ∨ (v (.inl a)).val = c.val
    rw [show v (.inl a) = f (.inl a) from Function.extend_apply' g f _ ha]
    exact (by decide : ∀ b : Color, b = neutral ∨
      ((if b = 1 then (1 : Bit) else 0) : Bit).val = b.val) c
  · intro e
    rw [encodeVertices_edge h, hv]
    rfl

theorem realize_state (h : Valid3P I) (S : Finset (Axis I)) (q : State S) :
    ∃ x, Realizes S x q := by
  let u : Edge I q.1 → Bit := fun e => if he : Crosses S e then q.2 ⟨e, he⟩ else 0
  obtain ⟨x, hx, hu⟩ := realize_edges h q.1 u
  refine ⟨x, hx, fun e => ?_⟩
  rw [hu]
  exact dite_eq_left e.property

abbrev Row (S : Finset (Axis I)) := {i // i ∈ S} → Bit
abbrev Col (S : Finset (Axis I)) := {i // i ∉ S} → Bit

def joinBits (S : Finset (Axis I)) (l : Row S) (r : Col S) : Bits I :=
  fun i => if hi : i ∈ S then l ⟨i, hi⟩ else r ⟨i, hi⟩

theorem agree_row (S : Finset (Axis I)) (l : Row S) (r r' : Col S) :
    Agree S true (joinBits S l r) (joinBits S l r') := by
  intro a ha
  have hm : a ∈ S := of_decide_eq_true ha
  simp [joinBits, hm]

theorem agree_col (S : Finset (Axis I)) (l l' : Row S) (r : Col S) :
    Agree S false (joinBits S l r) (joinBits S l' r) := by
  intro a ha
  have hm : a ∉ S := of_decide_eq_false ha
  simp [joinBits, hm]

/-- Every state occurs in some row and in some column. -/
theorem trace_both (h : Valid3P I) (S : Finset (Axis I)) (q : State S) :
    (∃ l, Trace S true (joinBits S l 0) q) ∧ (∃ r, Trace S false (joinBits S 0 r) q) := by
  obtain ⟨x, hx⟩ := realize_state h S q
  let l : Row S := fun i => x i.val
  let r : Col S := fun i => x i.val
  have hjoin : joinBits S l r = x := by
    funext i
    unfold joinBits
    split <;> rfl
  exact ⟨⟨l, x, hjoin ▸ agree_row S l 0 r, hx⟩, ⟨r, x, hjoin ▸ agree_col S 0 l r, hx⟩⟩

end Separated

open Separated in
/-- With opposite whole endpoints the three sectors contribute a direct sum,
and each crossing edge in a fixed sector contributes a factor of two. -/
theorem rank_separated (K : Type) [Field K] {I : Instance} (h : Valid3P I)
    (S : Finset (Axis I)) (hs : Separated S) :
    cutRank (gadget K I) S = sectorCost (crossCount S 0) (crossCount S 1) (crossCount S neutral) := by
  rw [← card_state S]
  refine Guard.rank_indicator (flatten (gadget K I) S)
    (fun l => Trace S true (joinBits S l 0))
    (fun r => Trace S false (joinBits S 0 r))
    (fun _ => trace_unique hs true _) (fun _ => trace_unique hs false _)
    (fun q => (trace_both h S q).1) (fun q => (trace_both h S q).2) ?_
  intro l r
  have he : (∃ c, Sector c (joinBits S l r)) ↔
      ∃ q, Trace S true (joinBits S l 0) q ∧ Trace S false (joinBits S 0 r) q := by
    rw [sector_iff_traces hs]
    exact exists_congr fun q =>
      and_congr ((agree_row S l r 0).trace_iff q) ((agree_col S l 0 r).trace_iff q)
  change (if ∃ c, Sector c (joinBits S l r) then (1 : K) else 0) = _
  by_cases ht : ∃ c, Sector c (joinBits S l r)
  · rw [ite_eq_left ht, ite_eq_left (he.mp ht)]
  · rw [ite_eq_right ht, ite_eq_right (mt he.mpr ht)]

theorem rank_separated_le_five (K : Type) [Field K] {I : Instance} (h : Valid3P I)
    (S : Finset (Axis I)) (hs : Separated S) :
    cutRank (gadget K I) S ≤ 5 ↔
      crossCount S 0 ≤ 1 ∧ crossCount S 1 ≤ 1 ∧ crossCount S neutral ≤ 1 ∧
      crossCount S 0 + crossCount S 1 + crossCount S neutral ≤ 2 := by
  rw [rank_separated K h S hs, sectorCost_le_five]

end TTOrder
