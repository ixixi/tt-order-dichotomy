module

public import TTOrder.Clock.Central

/-! Ordinary crossing edges give a minor even when endpoint labels are split.
At low rank one can find a vertex whose numbered edges stay on its side. -/

@[expose] public section
namespace TTOrder.Clock

variable {I : Instance} {K : Type} [Field K] {S : Finset (Axis I)} {c : Color}

def mix (S : Finset (Axis I)) (x y : Bits I) : Bits I :=
  fun a => if a ∈ S then x a else y a

@[simp] theorem mix_self (S : Finset (Axis I)) (x : Bits I) : mix S x x = x := by
  funext a
  simp [mix]

/-- Specify the first bit of each endpoint word independently. -/
def decorate (c : Color) (v : Vertex I → Bit) (u : Bool → Bit) : Bits I
  | .inl a => v (.inl a)
  | .inr (s, i) => guardRep (guardLabel c (v (.inr s))) (u s) i

theorem decorate_label (c : Color) (v : Vertex I → Bit) (u : Bool → Bit) (s : Bool) :
    endpointLabel (decorate c v u) s = guardLabel c (v (.inr s)) :=
  guardCode_rep _ _

def Good (c : Color) (v : Vertex I → Bit) : Prop :=
  (∀ e : Edge I c, v (edgeEnd (e, true)) = partnerBit c (v (edgeEnd (e, false)))) ∧
  (∀ a : Ordinary I, ¬ Matched I c (.inl a) → c = neutral ∨ (v (.inl a)).val = c.val)

theorem Good.sector (h : Valid3P I) {v : Vertex I → Bit} (hg : Good c v) (u : Bool → Bit) :
    Sector c (decorate c v u) := by
  have he (z : Edge I c × Bool) : vertexBit (decorate c v u) (edgeEnd z) = v (edgeEnd z) := by
    have hm : Matched I c (edgeEnd z) := ⟨z, rfl⟩
    generalize edgeEnd z = a at hm ⊢
    cases a with
    | inl => rfl
    | inr s =>
      have hc := (matched_endpoint_iff h c s).mp hm
      rw [hc, vertexBit, decorate_label, guardBit_label]
  refine ⟨fun s => ?_, fun e => ?_, hg.2⟩
  · rw [decorate_label, guardColor_label]
  · rw [he, he, hg.1]

def Interior (S : Finset (Axis I)) (a : Vertex I) : Prop :=
  ∃ v : Ordinary I, a = .inl v ∧ Sum.inl v ∈ S

instance (S : Finset (Axis I)) (a : Vertex I) : Decidable (Interior S a) := by
  unfold Interior
  infer_instance

def Boundary (S : Finset (Axis I)) (c : Color) : Finset (Edge I c) := by
  exact Finset.univ.filter fun e => ∃ b, Interior S (edgeEnd (e, b)) ∧
    Interior Sᶜ (edgeEnd (e, !b))

theorem boundary_iff (e : Edge I c) :
    e ∈ Boundary S c ↔ ∃ b, Interior S (edgeEnd (e, b)) ∧ Interior Sᶜ (edgeEnd (e, !b)) := by
  simp [Boundary]

def Numbered (c : Color) : Prop := c ≠ neutral

theorem Numbered.bit_eq (hc : Numbered c) :
    ((if c = 1 then (1 : Bit) else 0) : Bit).val = c.val := by
  exact (by decide : ∀ d : Color, d ≠ neutral →
    ((if d = 1 then (1 : Bit) else 0) : Bit).val = d.val) _ hc

theorem Numbered.equal (hc : Numbered c) {x : Bits I} (hx : Sector c x)
    (e : Edge I c) (b : Bool) :
    vertexBit x (edgeEnd (e, b)) = vertexBit x (edgeEnd (e, !b)) := by
  have he := hx.2.1 e
  rw [partnerBit, ite_eq_right hc] at he
  cases b
  · exact he.symm
  · exact he

theorem Numbered.constant (hc : Numbered c) :
    Good (I := I) c (fun _ => if c = 1 then 1 else 0) := by
  exact ⟨fun _ => (ite_eq_right hc).symm, fun _ _ => .inr hc.bit_eq⟩

theorem Numbered.assign (hc : Numbered c) (u : Edge I c → Bit) :
    ∃ v : Vertex I → Bit, Good c v ∧ ∀ e b, v (edgeEnd (e, b)) = u e := by
  let g := fun z : Edge I c × Bool => u z.1
  let f := fun _ : Vertex I => if c = 1 then (1 : Bit) else 0
  let v := Function.extend edgeEnd g f
  have hv (e : Edge I c) (b : Bool) : v (edgeEnd (e, b)) = u e :=
    (colors_matching I c).extend_apply g f (e, b)
  refine ⟨v, ⟨?_, ?_⟩, hv⟩
  · intro e
    rw [hv, hv, partnerBit, ite_eq_right hc]
  · intro a ha
    rw [show v (.inl a) = f (.inl a) from Function.extend_apply' g f _ ha]
    exact .inr hc.bit_eq

theorem boundary_realize (h : Valid3P I) (hc : Numbered c) (u : Boundary S c → Bit) :
    ∃ x : Bits I, Sector c x ∧
      (∀ e : Boundary S c, ∀ b, vertexBit x (edgeEnd (e.val, b)) = u e) ∧
      (∀ s, readGuard x s = guardRep (guardLabel c 0) 0) := by
  let f : Edge I c → Bit := fun e => if he : e ∈ Boundary S c then u ⟨e, he⟩ else 0
  obtain ⟨v, hv, he⟩ := hc.assign f
  have hg (s : Bool) : guardLabel c (v (.inr s)) = guardLabel c 0 := by
    by_cases hz : c = 0
    · obtain ⟨⟨e, b⟩, hb⟩ := (matched_endpoint_iff h c s).mpr hz
      have hn : e ∉ Boundary S c := by
        intro hm
        obtain ⟨a, ⟨w, hw, _⟩, ⟨w', hw', _⟩⟩ := (boundary_iff e).mp hm
        by_cases heq : b = a
        · rw [heq, hw] at hb
          contradiction
        · rw [Bool.eq_not_of_ne heq, hw'] at hb
          contradiction
      rw [← hb, he]
      simp [f, hn]
    · simp [guardLabel, hz]
  let x := decorate c v (fun _ => 0)
  refine ⟨x, hv.sector h _, ?_, ?_⟩
  · intro e b
    obtain ⟨a, ⟨w, hw, _⟩, ⟨w', hw', _⟩⟩ := (boundary_iff e.val).mp e.property
    have hv' := he e.val b
    rw [show f e.val = u e from dite_eq_left e.property] at hv'
    by_cases ha : b = a
    · rw [ha, hw] at hv' ⊢
      exact hv'
    · rw [Bool.eq_not_of_ne ha, hw'] at hv' ⊢
      exact hv'
  · intro s
    change guardRep (guardLabel c (v (.inr s))) 0 = _
    rw [hg]

/-- Reading either bit of an ordinary crossing edge determines its recorded value. -/
theorem boundary_rank (K : Type) [Field K] (h : Valid3P I) (S : Finset (Axis I))
    (hc : Numbered c) : 2 ^ (Boundary S c).card ≤ cutRank (gadget K I) S := by
  let Q := Boundary S c → Bit
  choose x hx he hg using (fun u : Q => boundary_realize h hc u)
  let l := fun (u : Q) (a : {i // i ∈ S}) => x u a.val
  let r := fun (u : Q) (a : {i // i ∉ S}) => x u a.val
  have hm : (flatten (gadget K I) S).submatrix l r = 1 := by
    ext u v
    rw [Matrix.submatrix_apply, Matrix.one_apply]
    change gadget K I (mix S (x u) (x v)) = _
    by_cases hu : u = v
    · subst v
      rw [mix_self, gadget, ite_eq_left ⟨c, hx u⟩, ite_eq_left rfl]
    · rw [ite_eq_right hu, gadget, ite_eq_right]
      rintro ⟨d, hd⟩
      have hlabel : readGuard (mix S (x u) (x v)) false = guardRep (guardLabel c 0) 0 := by
        funext i
        change (if Sum.inr (false, i) ∈ S then readGuard (x u) false i else
          readGuard (x v) false i) = _
        rw [hg, hg, ite_self]
      have heq := hd.1 false
      rw [endpointLabel, hlabel, guardCode_rep, guardColor_label] at heq
      subst d
      apply hu
      funext e
      obtain ⟨b, ⟨a, ha, hm⟩, ⟨a', ha', hm'⟩⟩ := (boundary_iff e.val).mp e.property
      rw [← he u e b, ← he v e (!b)]
      have hbit := hc.equal hd e.val b
      rw [ha, ha'] at hbit ⊢
      simpa [vertexBit, mix, hm, Finset.mem_compl.mp hm'] using hbit
  have hr := (flatten (gadget K I) S).rank_submatrix_le l r
  rw [hm, Matrix.rank_one] at hr
  simpa only [Q, Bit, Fintype.card_fun, Fintype.card_fin, Fintype.card_coe, cutRank] using hr

theorem boundary_le_two (h : Valid3P I) (hs : cutRank (gadget K I) S ≤ 5)
    (hc : Numbered c) : (Boundary S c).card ≤ 2 := by
  by_contra hbad
  have hl : 2 ^ 3 ≤ 5 := (Nat.pow_le_pow_right (by decide : 2 > 0) (by omega :
    3 ≤ (Boundary S c).card)).trans ((boundary_rank K h S hc).trans hs)
  exact (by decide : ¬ (2 : ℕ) ^ 3 ≤ 5) hl

/-- Only the row endpoint of a crossing can disqualify a row vertex. -/
def badRows (S : Finset (Axis I)) (c : Color) :=
  (Boundary S c).image fun e =>
    if Interior S (edgeEnd (e, false)) then edgeEnd (e, false) else edgeEnd (e, true)

theorem mem_badRows {e : Edge I c} {b : Bool} (hl : Interior S (edgeEnd (e, b)))
    (hr : Interior Sᶜ (edgeEnd (e, !b))) : edgeEnd (e, b) ∈ badRows S c := by
  refine Finset.mem_image.mpr ⟨e, (boundary_iff e).mpr ⟨b, hl, hr⟩, ?_⟩
  cases b with
  | false => exact ite_eq_left hl
  | true =>
    apply ite_eq_right
    rintro ⟨v, hv, hm⟩
    obtain ⟨w, hw, hn⟩ := hr
    have he : v = w := Sum.inl.inj (hv.symm.trans hw)
    subst w
    exact Finset.mem_compl.mp hn hm

def Safe (S : Finset (Axis I)) (v : Ordinary I) : Prop :=
  Sum.inl v ∈ S ∧ ∀ (c : Color), Numbered c → ∀ (e : Edge I c) (b : Bool),
    edgeEnd (e, b) = .inl v → Interior S (edgeEnd (e, !b))

theorem exists_safe (h : Valid3P I) (hs : cutRank (gadget K I) S ≤ 5)
    (hn : 7 ≤ (ordinaryAt S).card) : ∃ v, Safe S v := by
  choose z hz using fun s => (matched_endpoint_iff h 0 s).mpr rfl
  let near := Finset.univ.image fun s => edgeEnd ((z s).1, !(z s).2)
  let bad := badRows S 0 ∪ badRows S 1 ∪ near
  have hnear : near.card ≤ 2 := by
    apply Finset.card_image_le.trans
    simp
  have hb (d : Color) (hd : Numbered d) : (badRows S d).card ≤ 2 :=
    Finset.card_image_le.trans (boundary_le_two h hs hd)
  have hbad : bad.card ≤ 6 :=
    (Finset.card_union_le _ _).trans (Nat.add_le_add
      ((Finset.card_union_le _ _).trans (Nat.add_le_add
        (hb 0 (by decide : (0 : Color) ≠ neutral)) (hb 1 (by decide : (1 : Color) ≠ neutral)))) hnear)
  have hlt : bad.card < ((ordinaryAt S).image (Sum.inl : Ordinary I → Vertex I)).card := by
    rw [Finset.card_image_of_injective _ Sum.inl_injective]
    omega
  obtain ⟨a, ha, hgood⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp ha
  have hmem := (Finset.mem_filter.mp hv).2
  refine ⟨v, hmem, ?_⟩
  intro c hc e b he
  cases hp : edgeEnd (e, !b) with
  | inr s =>
    have hzero := (matched_endpoint_iff h c s).mp ⟨(e, !b), hp⟩
    subst c
    have hz' : z s = (e, !b) := colors_matching I 0 ((hz s).trans hp.symm)
    exfalso
    apply hgood
    refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨s, Finset.mem_univ _, ?_⟩)
    simpa [hz'] using he
  | inl w =>
    refine ⟨w, rfl, ?_⟩
    by_contra hw
    have hrow := mem_badRows (e := e) (b := b) (S := S)
      ⟨v, he, hmem⟩ ⟨w, hp, Finset.mem_compl.mpr hw⟩
    rw [he] at hrow
    apply hgood
    apply Finset.mem_union_left
    have hcases : c = 0 ∨ c = 1 := (by decide :
      ∀ d : Color, d ≠ neutral → d = 0 ∨ d = 1) c hc
    rcases hcases with rfl | rfl
    · exact Finset.mem_union_left _ hrow
    · exact Finset.mem_union_right _ hrow

end TTOrder.Clock
