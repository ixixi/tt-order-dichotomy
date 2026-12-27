module

public import TTOrder.Clock.Split

/-! A concrete representative per crossing state. The bits on a matching
are filled from the state, with zero at unused edge positions. -/

@[expose] public section
namespace TTOrder.Input

open Separated

variable {I : Instance} {S : Finset (Axis I)} {c : Color}

/-- Enumerate a finite coded set in increasing code order. -/
def numbering (A : Type) [Fintype A] [Encodable A] : Fin (Fintype.card A) ≃ A :=
  letI : LinearOrder A := LinearOrder.lift' Encodable.encode Encodable.encode_injective
  ((Finset.univ (α := A)).orderIsoOfFin Finset.card_univ).toEquiv.trans
    (Equiv.subtypeUnivEquiv Finset.mem_univ)

abbrev width (S : Finset (Axis I)) := Fintype.card (State S)

def states (S : Finset (Axis I)) : Fin (width S) ≃ State S := numbering (State S)

def vertexValue (c : Color) (u : Edge I c → Bit) (v : Vertex I) : Bit :=
  if h : Matched I c v then
    let z := Fintype.choose (fun z => edgeEnd z = v) (show ∃! z : Edge I c × Bool, edgeEnd z = v from
      by obtain ⟨z, hz⟩ := h; exact ⟨z, hz, fun y hy => colors_matching I c (hy.trans hz.symm)⟩)
    if z.2 then partnerBit c (u z.1) else u z.1
  else if c = 1 then 1 else 0

theorem vertexValue_edge (u : Edge I c → Bit) (z : Edge I c × Bool) :
    vertexValue c u (edgeEnd z) = if z.2 then partnerBit c (u z.1) else u z.1 := by
  have hm : Matched I c (edgeEnd z) := ⟨z, rfl⟩
  unfold vertexValue
  rw [dite_eq_left hm]
  have he (h : ∃! y : Edge I c × Bool, edgeEnd y = edgeEnd z) :
      Fintype.choose _ h = z := colors_matching I c (Fintype.choose_spec _ h)
  simp only [he]

def edgeValue (S : Finset (Axis I)) (q : State S) (e : Edge I q.1) : Bit :=
  if h : Crosses S e then q.2 ⟨e, h⟩ else 0

def representative (S : Finset (Axis I)) (q : State S) : Bits I :=
  encodeVertices q.1 (vertexValue q.1 (edgeValue S q))

theorem realizes (h : Valid3P I) (q : State S) : Realizes S (representative S q) q := by
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · intro s
    rw [representative, encodeVertices_label, guardColor_label]
  · intro e
    rw [representative, encodeVertices_edge h, encodeVertices_edge h, vertexValue_edge, vertexValue_edge]
    rfl
  · intro a ha
    change q.1 = neutral ∨ (vertexValue _ _ (.inl a)).val = q.1.val
    rw [vertexValue, dite_eq_right ha]
    exact (by decide : ∀ b : Color, b = neutral ∨
      ((if b = 1 then (1 : Bit) else 0) : Bit).val = b.val) q.1
  · intro e
    rw [representative, encodeVertices_edge h, vertexValue_edge]
    exact dite_eq_left e.property

open Clock (mix)

def Accept (x : Bits I) : Prop := ∃ c, Sector c x

instance (x : Bits I) : Decidable (Accept x) := by unfold Accept; infer_instance

def rep (S : Finset (Axis I)) (j : Fin (width S)) := representative S (states S j)

def prefixOK (S : Finset (Axis I)) (x : Bits I) (j : Fin (width S)) :=
  Accept (mix S x (rep S j))

instance (S : Finset (Axis I)) (x : Bits I) (j : Fin (width S)) : Decidable (prefixOK S x j) :=
  inferInstanceAs (Decidable (Accept _))

def suffixOK (S : Finset (Axis I)) (j : Fin (width S)) (x : Bits I) :=
  Accept (mix S (rep S j) x)

theorem left_agree (S : Finset (Axis I)) (x y : Bits I) : Agree S true (mix S x y) x := by
  intro a ha
  simp [mix, show a ∈ S from of_decide_eq_true ha]

theorem right_agree (S : Finset (Axis I)) (x y : Bits I) : Agree S false (mix S x y) y := by
  intro a ha
  simp [mix, show a ∉ S from of_decide_eq_false ha]

theorem check_iff_trace (h : Valid3P I) (hs : Separated S) (x : Bits I)
    (j : Fin (width S)) :
    (prefixOK S x j ↔ Trace S true x (states S j)) ∧
    (suffixOK S j x ↔ Trace S false x (states S j)) := by
  have hr (d : Bool) : Trace S d (rep S j) (states S j) :=
    ⟨_, fun _ _ => rfl, realizes h _⟩
  constructor
  · rw [prefixOK, Accept, sector_iff_traces hs]
    simp only [(left_agree S x (rep S j)).trace_iff, (right_agree S x (rep S j)).trace_iff]
    constructor
    · rintro ⟨q, hq, hr'⟩
      exact (trace_unique hs _ _ q _ hr' (hr false)) ▸ hq
    · exact fun hq => ⟨_, hq, hr false⟩
  · rw [suffixOK, Accept, sector_iff_traces hs]
    simp only [(left_agree S (rep S j) x).trace_iff, (right_agree S (rep S j) x).trace_iff]
    constructor
    · rintro ⟨q, hr', hq⟩
      exact (trace_unique hs _ _ q _ hr' (hr true)) ▸ hq
    · exact fun hq => ⟨_, hr true, hq⟩

theorem unique_next (h : Valid3P I) (hs : Separated S) (x : Bits I)
    (j k : Fin (width S)) (hj : prefixOK S x j) (hk : prefixOK S x k) : j = k :=
  (states S).injective (trace_unique hs true x _ _
    ((check_iff_trace h hs x j).1.mp hj) ((check_iff_trace h hs x k).1.mp hk))

theorem accept_mix (h : Valid3P I) (hs : Separated S) (x y : Bits I) :
    Accept (mix S x y) ↔ ∃ j, prefixOK S x j ∧ suffixOK S j y := by
  rw [Accept, sector_iff_traces hs]
  simp only [(left_agree S x y).trace_iff, (right_agree S x y).trace_iff,
    fun j => (check_iff_trace h hs x j).1, fun j => (check_iff_trace h hs y j).2]
  exact (states S).surjective.exists

/-- Recheck the prefix with a single new bit. The representative need only
agree on the axes already read. -/
def write (x : Bits I) (a : Axis I) (b : Bit) : Bits I := fun i => if i = a then b else x i

theorem ordinary_step (h : Valid3P I) (a : Axis I) (ha : a ∉ S)
    (hs : Separated (insert a S)) (j : Fin (width S)) (x : Bits I) :
    suffixOK S j x ↔ ∃ k, prefixOK (insert a S) (write (rep S j) a (x a)) k ∧
      suffixOK (insert a S) k x := by
  rw [← accept_mix h hs, suffixOK]
  apply iff_of_eq
  congr 1
  funext i
  by_cases hi : i = a
  · subst i; simp [mix, ha, write]
  · simp [mix, hi, write]

end TTOrder.Input
