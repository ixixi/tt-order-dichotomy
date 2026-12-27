module

public import TTOrder.Upper.Window.Candidates

/-! With at most one tracked opening and a persistent property of open
cuts, two candidates suffice for one to have constant type. -/

@[expose] public section
namespace TTOrder.Window

variable {I : Type} [DecidableEq I] {J Y : Finset I} {w : List I}
  {G : Finset (Finset I)} {q : ℕ} (W : Window J w G q)

/-- A property may change from false to true across gaps of arbitrary
length. No assumption is made about the property in a gap. -/
theorem constant_candidate {r : Finset I → ℕ} {d : ℕ} (h : Walk r d J Y w)
    (hc : 2 ≤ W.candidates.card)
    (ho : ∀ t, W.a ≤ t → t ≤ W.b → (openBlocks G (cutAt J w t)).card ≤ 1)
    (τ : ℕ → Prop)
    (hm : ∀ t u, W.a ≤ t → t ≤ u → u ≤ W.b →
      (openBlocks G (cutAt J w t)).Nonempty → (openBlocks G (cutAt J w u)).Nonempty →
      τ t → τ u) :
    ∃ B ∈ W.candidates, ∃ t, B ∈ openBlocks G (cutAt J w t) ∧
      ∀ u, B ∈ openBlocks G (cutAt J w u) → (τ u ↔ τ t) := by
  classical
  by_contra hbad
  have mixed (B) (hb : B ∈ W.candidates) :
      ∃ i j, B ∈ openBlocks G (cutAt J w i) ∧ B ∈ openBlocks G (cutAt J w j) ∧ ¬τ i ∧ τ j := by
    obtain ⟨t,_,_,ht⟩ := W.exists_open h hb
    have h' : ¬∀ u, B ∈ openBlocks G (cutAt J w u) → (τ u ↔ τ t) :=
      fun e => hbad ⟨B,hb,t,ht,e⟩
    obtain ⟨u,hu⟩ := not_forall.mp h'
    obtain ⟨hu,hn⟩ := not_imp.mp hu
    by_cases he : τ t
    · exact ⟨u,t,hu,ht,fun e => hn ⟨fun _ => he,fun _ => e⟩,he⟩
    exact ⟨t,u,ht,hu,he,by_contra fun e => hn ⟨fun a => (e a).elim,fun a => (he a).elim⟩⟩
  obtain ⟨B,hb,E,he,hne⟩ := Finset.one_lt_card.mp hc
  obtain ⟨i,j,hi,hj,h₁,h₂⟩ := mixed B hb
  obtain ⟨u,v,hu,hv,h₃,h₄⟩ := mixed E he
  have hi' := W.interior hb hi
  have hu' := W.interior he hu
  apply hne
  rcases le_total i u with h | h
  · have hut : u ≤ j := le_of_not_gt fun e => h₃
      (hm j u (W.interior hb hj).1.le e.le hu'.2.le ⟨B,hj⟩ ⟨E,hu⟩ h₂)
    exact Finset.card_le_one.mp (ho u hu'.1.le hu'.2.le) B (open_between h hut hi hj) E hu
  have hit : i ≤ v := le_of_not_gt fun e => h₁
    (hm v i (W.interior he hv).1.le e.le hi'.2.le ⟨E,hv⟩ ⟨B,hi⟩ h₄)
  exact Finset.card_le_one.mp (ho i hi'.1.le hi'.2.le) B hi E (open_between h hit hu hv)

end TTOrder.Window
