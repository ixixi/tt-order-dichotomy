module

public import TTOrder.Clock.Paths

/-! Three-bit endpoint labels and the coefficient rule of §8. All bit
operations take place before the resulting indicator is read in the field. -/

@[expose] public section
namespace TTOrder

abbrev Bit := Fin 2
abbrev GuardWord := Fin 3 → Bit
abbrev Label := Fin 4
abbrev BinaryTensor (K : Type) (I : Instance) := Tensor K (fun _ : Axis I => 2)
abbrev Bits (I : Instance) := Coord (fun _ : Axis I => 2)

def bitBool (b : Bit) : Bool := decide (b = 1)

def bitOfBool (b : Bool) : Bit := if b then 1 else 0

def flipBit (b : Bit) : Bit := bitOfBool (!bitBool b)

/-- The high and low bits of the label are respectively v XOR u and w XOR u. -/
def guardCode (x : GuardWord) : Label :=
  let hi := Bool.xor (bitBool (x 1)) (bitBool (x 0))
  let lo := Bool.xor (bitBool (x 2)) (bitBool (x 0))
  ⟨2 * hi.toNat + lo.toNat, by have := hi.toNat_le; have := lo.toNat_le; omega⟩

/-- Fixing the first bit chooses a unique representative. -/
def guardRep (q : Label) (u : Bit) : GuardWord := fun i =>
  if i = 0 then u else
    bitOfBool (Bool.xor (if i = 1 then decide (2 ≤ q.val) else decide (q.val % 2 = 1)) (bitBool u))

@[simp] theorem guardCode_rep : ∀ (q : Label) (u : Bit), guardCode (guardRep q u) = q := by
  decide

@[simp] theorem guardRep_first (q : Label) (u : Bit) : guardRep q u 0 = u := rfl

theorem guardRep_flip : ∀ (q : Label) (u : Bit) (i : Fin 3),
    guardRep q (flipBit u) i = flipBit (guardRep q u i) := by
  decide

theorem guardRep_injective (q : Label) (i : Fin 3) : Function.Injective (fun u => guardRep q u i) := by
  intro u v
  exact (by decide : ∀ (r : Label) (j : Fin 3) (u v : Bit),
    guardRep r u j = guardRep r v j → u = v) q i u v

theorem guardRep_code (x : GuardWord) : guardRep (guardCode x) (x 0) = x := by
  let tab (u v w : Bit) : GuardWord := fun i => if i = 0 then u else if i = 1 then v else w
  have htab : ∀ (u v w : Bit) (i : Fin 3),
      guardRep (guardCode (tab u v w)) u i = tab u v w i := by
    unfold tab
    decide
  have hx : tab (x 0) (x 1) (x 2) = x := by
    funext i
    have hi : i = 0 ∨ i = 1 ∨ i = 2 := (by decide : ∀ j : Fin 3, j = 0 ∨ j = 1 ∨ j = 2) i
    rcases hi with rfl | rfl | rfl <;> rfl
  exact hx ▸ funext (htab (x 0) (x 1) (x 2))

theorem guardCode_iff (x : GuardWord) (q : Label) :
    guardCode x = q ↔ x = guardRep q 0 ∨ x = guardRep q 1 := by
  constructor
  · rintro rfl
    have h := (guardRep_code x).symm
    rcases (show x 0 = 0 ∨ x 0 = 1 from (by decide : ∀ b : Bit, b = 0 ∨ b = 1) _) with he | he
    · left
      rwa [he] at h
    · right
      rwa [he] at h
  · rintro (rfl | rfl) <;> exact guardCode_rep _ _

def guardColor (q : Label) : Color :=
  if q.val < 2 then 0 else if q.val = 2 then 1 else neutral

def guardBit (q : Label) : Bit := if q = 1 then 1 else 0

def guardLabel (c : Color) (b : Bit) : Label :=
  if c = 0 then ⟨b.val, by omega⟩ else if c = 1 then 2 else 3

@[simp] theorem guardColor_label : ∀ c b, guardColor (guardLabel c b) = c := by decide

@[simp] theorem guardBit_label : ∀ b, guardBit (guardLabel 0 b) = b := by decide

@[simp] theorem guardLabel_color_bit : ∀ q, guardLabel (guardColor q) (guardBit q) = q := by
  decide

variable {I : Instance}

def readGuard (x : Bits I) (s : Bool) : GuardWord := fun i => x (.inr (s, i))

def endpointLabel (x : Bits I) (s : Bool) : Label := guardCode (readGuard x s)

def vertexBit (x : Bits I) : Vertex I → Bit
  | .inl v => x (.inl v)
  | .inr s => guardBit (endpointLabel x s)

/-- The partner bit must be equal in either numbered color and opposite in N. -/
def partnerBit (c : Color) (b : Bit) : Bit := if c = neutral then flipBit b else b

@[simp] theorem partnerBit_twice : ∀ c b, partnerBit c (partnerBit c b) = b := by decide

theorem partnerBit_neutral : ∀ b b', b' = partnerBit neutral b ↔ b ≠ b' := by decide

def Matched (I : Instance) (c : Color) (v : Vertex I) : Prop :=
  ∃ z : Edge I c × Bool, edgeEnd z = v

instance (I : Instance) (c : Color) (v : Vertex I) : Decidable (Matched I c v) := by
  unfold Matched
  infer_instance

def Sector (c : Color) (x : Bits I) : Prop :=
  (∀ s, guardColor (endpointLabel x s) = c) ∧
  (∀ e : Edge I c, vertexBit x (edgeEnd (e, true)) =
    partnerBit c (vertexBit x (edgeEnd (e, false)))) ∧
  (∀ v : Ordinary I, ¬ Matched I c (.inl v) → c = neutral ∨ (x (.inl v)).val = c.val)

instance (c : Color) (x : Bits I) : Decidable (Sector c x) := by
  unfold Sector
  infer_instance

theorem Sector.unique {c d : Color} {x : Bits I} (h : Sector c x) (h' : Sector d x) :
    c = d := (h.1 false).symm.trans (h'.1 false)

def gadget (K : Type) [Zero K] [One K] (I : Instance) : BinaryTensor K I :=
  fun x => if ∃ c, Sector c x then 1 else 0

theorem gadget_binary (K : Type) [Zero K] [One K] (I : Instance) (x : Bits I) :
    gadget K I x = 0 ∨ gadget K I x = 1 := by
  unfold gadget
  split <;> simp

/-- The sector indicators have pairwise disjoint supports, in every characteristic. -/
theorem guard_tensor (K : Type) [Field K] (I : Instance) (x : Bits I) :
    gadget K I x = ∑ c : Color, if Sector c x then (1 : K) else 0 := by
  unfold gadget
  split
  · rename_i he
    obtain ⟨c, hc⟩ := he
    rw [Finset.sum_eq_single_of_mem c (Finset.mem_univ c), ite_eq_left hc]
    intro d _ hd
    exact ite_eq_right fun h => hd (h.unique hc)
  · rename_i he
    symm
    exact Finset.sum_eq_zero fun c _ => ite_eq_right fun h => he ⟨c, h⟩

namespace Guard

open scoped Classical

/-- A row and a column may each specify one state or reject. If each
state occurs on each side, the matching matrix has rank exactly the
number of states. No independence assumptions on other rows are needed. -/
theorem rank_indicator {K A B Q : Type} [Field K] [Fintype B] [Fintype Q]
    (M : Matrix A B K) (L : A → Q → Prop) (R : B → Q → Prop)
    (hu : ∀ i q q', L i q → L i q' → q = q') (hv : ∀ j q q', R j q → R j q' → q = q')
    (hl : ∀ q, ∃ i, L i q) (hr : ∀ q, ∃ j, R j q)
    (hM : ∀ i j, M i j = if ∃ q, L i q ∧ R j q then 1 else 0) :
    M.rank = Fintype.card Q := by
  classical
  apply le_antisymm
  · let U : Matrix A Q K := Matrix.of fun i q => if L i q then 1 else 0
    let V : Matrix Q B K := Matrix.of fun q j => if R j q then 1 else 0
    have he : M = U * V := by
      ext i j
      rw [hM, Matrix.mul_apply]
      simp only [U, V, Matrix.of_apply]
      split
      · rename_i h
        obtain ⟨q, hq, hq'⟩ := h
        rw [Finset.sum_eq_single_of_mem q (Finset.mem_univ q)]
        · simp [hq, hq']
        intro p _ hp
        rw [ite_eq_right (show ¬L i p from fun h => hp (hu _ _ _ h hq)), zero_mul]
      · rename_i h
        symm
        refine Finset.sum_eq_zero fun q _ => ?_
        by_cases hq : L i q
        · simp [show ¬R j q from fun h' => h ⟨q, hq, h'⟩]
        · simp [hq]
    rw [he]
    exact (Matrix.rank_mul_le_left U V).trans (Matrix.rank_le_card_width U)
  · choose l lhs using hl
    choose r rhs using hr
    have he : M.submatrix l r = 1 := by
      ext q q'
      rw [Matrix.submatrix_apply, Matrix.one_apply, hM]
      by_cases h : q = q'
      · subst q'
        rw [ite_eq_left ⟨q, lhs q, rhs q⟩, ite_eq_left rfl]
      · have hn : ¬∃ z, L (l q) z ∧ R (r q') z := by
          rintro ⟨z, hz, hz'⟩
          exact h ((hu _ _ _ (lhs q) hz).trans (hv _ _ _ hz' (rhs q')))
        rw [ite_eq_right hn, ite_eq_right h]
    have h := Matrix.rank_submatrix_le M l r
    rw [he, Matrix.rank_one] at h
    exact h

end Guard

def guardIndicator (K : Type) [Zero K] [One K] (q : Label) : Tensor K (fun _ : Fin 3 => 2) :=
  fun x => if guardCode x = q then 1 else 0

/-- Every nonempty proper split distinguishes the two complementary words on both sides. -/
theorem guardRank (K : Type) [Field K] (q : Label) (S : Finset (Fin 3))
    (hs : S.Nonempty) (ht : ∃ i : Fin 3, i ∉ S) :
    cutRank (guardIndicator K q) S = 2 := by
  let L := fun (x : {i // i ∈ S} → Bit) (b : Bit) => ∀ i, x i = guardRep q b i.val
  let R := fun (y : {i // i ∉ S} → Bit) (b : Bit) => ∀ i, y i = guardRep q b i.val
  unfold cutRank
  conv_rhs => rw [← Fintype.card_fin 2]
  refine Guard.rank_indicator _ L R ?_ ?_ ?_ ?_ ?_
  · obtain ⟨i, hi⟩ := hs
    intro x b b' h h'
    exact guardRep_injective q i ((h ⟨i, hi⟩).symm.trans (h' ⟨i, hi⟩))
  · obtain ⟨i, hi⟩ := ht
    intro y b b' h h'
    exact guardRep_injective q i ((h ⟨i, hi⟩).symm.trans (h' ⟨i, hi⟩))
  · exact fun b => ⟨fun i => guardRep q b i.val, fun _ => rfl⟩
  · exact fun b => ⟨fun i => guardRep q b i.val, fun _ => rfl⟩
  · intro x y
    let z : GuardWord := fun i => if h : i ∈ S then x ⟨i, h⟩ else y ⟨i, h⟩
    have he : guardCode z = q ↔ ∃ b : Bit, L x b ∧ R y b := by
      constructor
      · intro h
        have hr := guardRep_code z
        rw [h] at hr
        refine ⟨z 0, ?_, ?_⟩
        · intro i
          rw [hr]
          simp [z, i.property]
        · intro i
          rw [hr]
          simp [z, i.property]
      · rintro ⟨b, hb, hb'⟩
        have hz : z = guardRep q b := by
          funext i
          unfold z
          split
          · rename_i hi
            exact hb ⟨i, hi⟩
          · rename_i hi
            exact hb' ⟨i, hi⟩
        rw [hz, guardCode_rep]
    change (if guardCode z = q then (1 : K) else 0) = _
    by_cases h : guardCode z = q
    · rw [ite_eq_left h, ite_eq_left (he.mp h)]
    · rw [ite_eq_right h, ite_eq_right (mt he.mpr h)]

theorem clockSlot_last (h : Valid3P I) : clockSlot I.B (clockSteps I - 1) = {0} := by
  have hm := h.1
  have hm' := clockSteps_succ h
  rw [← Nat.succ_pred_eq_of_pos hm, Nat.succ_mul] at hm'
  have hq : clockPeriod I.B = 2 * I.B + 2 := rfl
  rw [show clockSteps I - 1 = I.m.pred * clockPeriod I.B + 2 * I.B by omega,
    clockSlot_bin _ _ _ le_rfl, ite_eq_left (by omega)]

/-- Nonzero sectors never inspect the bit component of an endpoint label. -/
theorem matched_endpoint_iff (h : Valid3P I) (c : Color) (s : Bool) :
    Matched I c (.inr s) ↔ c = 0 := by
  have hm := clockSteps_ge h
  constructor
  · rintro ⟨⟨⟨⟨t, p⟩, hp⟩, b⟩, he⟩
    have ht := congrArg vertexTrack he
    have hv := congrArg vertexPos he
    simp only [edgeEnd, stepEnd, vertexTrack_at] at ht
    change t = none at ht
    subst t
    change c ∈ clockSlot I.B p.val at hp
    have hlt : p.val < clockSteps I := p.isLt
    cases s <;> cases b <;>
      simp only [edgeEnd, stepEnd, vertexPos_at, Bool.toNat_false, Bool.toNat_true] at hv <;>
      simp only [vertexPos] at hv
    · rw [show p.val = 0 by omega, clockSlot_zero, Finset.mem_singleton] at hp
      exact hp
    · omega
    · omega
    · rw [show p.val = clockSteps I - 1 by omega, clockSlot_last h, Finset.mem_singleton] at hp
      exact hp
  · rintro rfl
    cases s
    · let e : Step I := ⟨none, ⟨0, by simp only [steps]; omega⟩⟩
      have hz : (0 : Color) ∈ stepColors e := by
        change (0 : Color) ∈ clockSlot I.B 0
        simp [clockSlot_zero]
      exact ⟨(⟨e, hz⟩, false), rfl⟩
    · let e : Step I := ⟨none, ⟨clockSteps I - 1, by simp only [steps]; omega⟩⟩
      have hz : (0 : Color) ∈ stepColors e := by
        change (0 : Color) ∈ clockSlot I.B (clockSteps I - 1)
        simp [clockSlot_last h]
      refine ⟨(⟨e, hz⟩, true), ?_⟩
      simp only [edgeEnd, stepEnd, e, vertexAt, Bool.toNat_true]
      split_ifs <;> first | rfl | contradiction | omega

end TTOrder
