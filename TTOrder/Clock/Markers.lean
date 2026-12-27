module

public import TTOrder.Clock.Boundary

/-! Distinguish sectors on the row side using one safe vertex and its
neighbors. The two numbered sectors may exchange their order. -/

@[expose] public section
namespace TTOrder.Clock

variable {I : Instance} {S : Finset (Axis I)} {c d : Color}

theorem numbered_incident (v : Ordinary I) :
    ∃ c : Color, Numbered c ∧ Matched I c (.inl v) := by
  cases v with
  | inl p =>
    have hp := p.isLt
    let e : Step I := ⟨none, ⟨p.val + 1, by simp only [steps]; omega⟩⟩
    have he : stepEnd e false = .inl (.inl p) := by
      simp only [stepEnd, e, Bool.toNat_false, Nat.add_zero, vertexAt]
      split_ifs <;> first | omega | simp
    have hc : (0 : Color) ∈ stepColors e ∨ (1 : Color) ∈ stepColors e := by
      change (0 : Color) ∈ clockSlot I.B (p.val + 1) ∨ (1 : Color) ∈ clockSlot I.B (p.val + 1)
      unfold clockSlot
      split_ifs <;> simp
    rcases hc with hc | hc
    · exact ⟨0, by unfold Numbered; decide, (⟨e, hc⟩, false), he⟩
    · exact ⟨1, by unfold Numbered; decide, (⟨e, hc⟩, false), he⟩
  | inr z =>
    obtain ⟨i, p⟩ := z
    have hp := p.isLt
    obtain ⟨k, b, hk, hb, hodd⟩ :
        ∃ (k : ℕ) (b : Bool), k < 4 * I.a i + 17 ∧ k + b.toNat = p.val ∧ (k + 1) % 2 ≠ 0 := by
      by_cases h : p.val % 2 = 0
      · exact ⟨p.val, false, by omega, rfl, by omega⟩
      · exact ⟨p.val - 1, true, by omega, by simp; omega, by omega⟩
    let e : Step I := ⟨some i, ⟨k, hk⟩⟩
    let c := itemColor (I.a i) (k + 1)
    have hc : Numbered c := by
      unfold Numbered c itemColor
      rw [ite_eq_right hodd]
      split <;> decide
    have hm : c ∈ stepColors e := Finset.mem_singleton_self _
    refine ⟨c, hc, (⟨e, hm⟩, b), ?_⟩
    simp only [edgeEnd, stepEnd, e, vertexAt]
    congr 2
    refine Sigma.ext ?_ ?_
    · rfl
    exact heq_of_eq (Fin.ext hb)

/-- Two differently numbered edges cannot be parallel. -/
theorem numbered_distinct (e : Edge I 0) (f : Edge I 1) (b a : Bool)
    (he : edgeEnd (e, b) = edgeEnd (f, a)) :
    edgeEnd (e, !b) ≠ edgeEnd (f, !a) := by
  intro he'
  obtain ⟨⟨t, p⟩, hp⟩ := e
  obtain ⟨⟨u, q⟩, hq⟩ := f
  have ht := congrArg vertexTrack he
  have hv := congrArg vertexPos he
  have hv' := congrArg vertexPos he'
  simp only [edgeEnd, stepEnd, vertexTrack_at, vertexPos_at] at ht hv hv'
  subst u
  have hpq : p = q := by
    apply Fin.ext
    cases a <;> cases b <;> simp at hv hv' <;> omega
  subst q
  cases t with
  | none =>
    simp only [stepColors, stepWord, clockSlot] at hp hq
    split_ifs at hp hq <;> simp [neutral] at hp hq
  | some i =>
    simp only [stepColors, stepWord, Finset.mem_singleton] at hp hq
    exact (by decide : (0 : Color) ≠ 1) (hp.trans hq.symm)

/-- Membership of the ordinary row bits alone rules out the indicated color. -/
def Excludes (S : Finset (Axis I)) (v : Vertex I → Bit) (d : Color) : Prop :=
  ∀ x : Bits I, (∀ w : Ordinary I, Sum.inl w ∈ S → x (.inl w) = v (.inl w)) → ¬ Sector d x

variable {v : Ordinary I} {f : Vertex I → Bit}

theorem excludes_unmatched (hd : Numbered d) (hv : Sum.inl v ∈ S)
    (hm : ¬Matched I d (.inl v)) (hf : (f (.inl v)).val ≠ d.val) : Excludes S f d := by
  intro x hx hs
  apply hf
  rw [← hx v hv]
  exact (hs.2.2 v hm).resolve_left hd

theorem excludes_edge (hd : Numbered d) (hs : Safe S v)
    (e : Edge I d) (b : Bool) (he : edgeEnd (e, b) = .inl v)
    (hf : f (edgeEnd (e, b)) ≠ f (edgeEnd (e, !b))) : Excludes S f d := by
  obtain ⟨w, hw, hm⟩ := hs.2 d hd e b he
  intro x hx hy
  have hbit := hd.equal hy e b
  apply hf
  rw [he, hw, ← hx v hs.1, ← hx w hm]
  rw [he, hw] at hbit
  exact hbit

/-- Alternation on every path satisfies the neutral inequalities and
violates every numbered equality. Either bit can be set at a given vertex. -/
def alternating (p : ℕ) (z : Vertex I) : Bit :=
  ⟨(vertexPos z + p) % 2, Nat.mod_lt _ (by decide)⟩

theorem alternating_ne (p : ℕ) (e : Edge I d) (b : Bool) :
    alternating p (edgeEnd (e, b)) ≠ alternating p (edgeEnd (e, !b)) := by
  intro he
  have hv := congrArg Fin.val he
  cases b <;> simp only [alternating, edgeEnd, stepEnd, vertexPos_at, Bool.not_true, Bool.not_false,
    Bool.toNat_true, Bool.toNat_false] at hv <;> omega

theorem alternating_good (p : ℕ) : Good (I := I) neutral (alternating p) := by
  refine ⟨?_, fun _ _ => .inl rfl⟩
  intro e
  exact (partnerBit_neutral _ _).mpr (alternating_ne p e false)

/-- There is one assignment in sector N excluding both numbered sectors. -/
theorem neutral_witness (hs : Safe S v) :
    ∃ f, Good neutral f ∧ Excludes S f 0 ∧ Excludes S f 1 := by
  have h0 : Numbered 0 := by unfold Numbered; decide
  have h1 : Numbered 1 := by unfold Numbered; decide
  have hd (d : Color) (hn : Numbered d) (hm : Matched I d (.inl v)) (p : ℕ) :
      Excludes S (alternating p) d := by
    obtain ⟨⟨e, b⟩, he⟩ := hm
    exact excludes_edge hn hs e b he (alternating_ne p e b)
  have halt (d : Color) (hn : Numbered d) (hm : ¬ Matched I d (.inl v)) :
      ∃ p, Excludes S (alternating p) d := by
    by_cases h : (alternating 0 (.inl v)).val = d.val
    · refine ⟨1, excludes_unmatched hn hs.1 hm ?_⟩
      simp only [alternating] at h ⊢
      omega
    · exact ⟨0, excludes_unmatched hn hs.1 hm h⟩
  by_cases hm : Matched I 0 (.inl v)
  · by_cases hm' : Matched I 1 (.inl v)
    · exact ⟨_, alternating_good 0, hd 0 h0 hm 0, hd 1 h1 hm' 0⟩
    obtain ⟨p, hp⟩ := halt 1 h1 hm'
    exact ⟨_, alternating_good p, hd 0 h0 hm p, hp⟩
  · obtain ⟨d, hn, hm'⟩ := numbered_incident v
    have he : d = 1 := by
      rcases (by decide : ∀ d : Color, d ≠ neutral → d = 0 ∨ d = 1) d hn with rfl | h
      · exact (hm hm').elim
      · exact h
    subst d
    obtain ⟨p, hp⟩ := halt 0 h0 hm
    exact ⟨_, alternating_good p, hp, hd 1 h1 hm' p⟩

/-- If both numbered edges occur, change just the color-one edge at v.
Its two bits can be chosen independently of all the other one-edges. -/
theorem one_witness (hs : Safe S v) (hm : Matched I 1 (.inl v)) :
    ∃ f, Good 1 f ∧ Excludes S f 0 := by
  have h0 : Numbered 0 := by unfold Numbered; decide
  have h1 : Numbered 1 := by unfold Numbered; decide
  by_cases hm' : Matched I 0 (.inl v)
  · obtain ⟨⟨e, b⟩, he⟩ := hm'
    obtain ⟨⟨a, u⟩, ha⟩ := hm
    have hne := numbered_distinct e a b u (he.trans ha.symm)
    let g : Vertex I → Bit := fun z => if ∃ i, edgeEnd (a, i) = z then 0 else 1
    have hg : Good 1 g := by
      constructor
      · intro k
        have eq (i : Bool) : (∃ j, edgeEnd (a, j) = edgeEnd (k, i)) ↔ a = k := by
          constructor
          · rintro ⟨j, hj⟩
            exact congrArg Prod.fst (colors_matching I 1 hj)
          · rintro rfl
            exact ⟨i, rfl⟩
        simp only [g, partnerBit, ite_eq_right h1, eq]
      · intro w hw
        right
        have hn : ¬∃ i, edgeEnd (a, i) = .inl w := fun ⟨i, hi⟩ => hw ⟨(a, i), hi⟩
        rw [show g (.inl w) = 1 from ite_eq_right hn]
        rfl
    refine ⟨g, hg, excludes_edge h0 hs e b he ?_⟩
    have hn : ¬∃ i, edgeEnd (a, i) = edgeEnd (e, !b) := by
      rintro ⟨i, hi⟩
      by_cases hi' : i = u
      · subst i
        have hb := colors_matching I 0 ((he.trans ha.symm).trans hi)
        exact (Bool.not_eq_self b).mp (congrArg Prod.snd hb.symm)
      · rw [Bool.eq_not_of_ne hi'] at hi
        exact hne hi.symm
    unfold g
    rw [ite_eq_left ⟨u, ha.trans he.symm⟩, ite_eq_right hn]
    decide
  · exact ⟨_, h1.constant, excludes_unmatched h0 hs.1 hm' (by decide)⟩

theorem markers (hs : Safe S v) :
    ∃ (color : Fin 3 → Color) (word : Fin 3 → Vertex I → Bit),
      (∀ i, Good (color i) (word i)) ∧ ∀ i j, j < i → Excludes S (word i) (color j) := by
  have h0 : Numbered 0 := by unfold Numbered; decide
  have h1 : Numbered 1 := by unfold Numbered; decide
  obtain ⟨n, hn, hn0, hn1⟩ := neutral_witness hs
  obtain ⟨a, b, f, g, hf, hg, hgf, hna, hnb⟩ :
      ∃ (a b : Color) (f g : Vertex I → Bit),
        Good a f ∧ Good b g ∧ Excludes S g a ∧ Excludes S n a ∧ Excludes S n b := by
    by_cases hm : Matched I 1 (.inl v)
    · obtain ⟨g, hg, he⟩ := one_witness hs hm
      exact ⟨0, 1, _, g, h0.constant, hg, he, hn0, hn1⟩
    · exact ⟨1, 0, _, _, h1.constant, h0.constant,
        excludes_unmatched h1 hs.1 hm (by decide), hn1, hn0⟩
  refine ⟨fun i => if i = 0 then a else if i = 1 then b else neutral,
    fun i => if i = 0 then f else if i = 1 then g else n, ?_, ?_⟩
  · intro i
    dsimp only
    split_ifs <;> assumption
  · intro i j hj
    dsimp only
    split_ifs <;> first | assumption | omega

end TTOrder.Clock
