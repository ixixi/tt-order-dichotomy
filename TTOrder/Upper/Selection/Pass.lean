module

public import TTOrder.Upper.Selection.Context

/-! At an opening, find the type of the specialized cut by faithful
classification. A common successful type at all opening times gives an
actual order of the block with both endpoint tests. -/

@[expose] public section
namespace TTOrder.Selection

open Product Module Frozen

variable {I K : Type} [DecidableEq I] [Fintype I] [Field K] {n : I → ℕ}
  {T : Tensor K n} {L R S B Q P J Y : Finset I} {F E G : Finset (Finset I)}
  {w : List I} {t u : ℕ}
  {p : Pivot T (outer T L R S) Sᶜ (cutRank T S)}
  {A : Subalgebra K (Matrix (Fin (cutRank T S)) (Fin (cutRank T S)) K)}
  (W : Window J w G (spanningSize (finrank K A)))
  (hf : UniformFamily p.V (family T L R S) F A)

def Passes (E : Finset (Finset I)) (B Q : Finset I) (τ : Kind K A) : Prop :=
  letI : CommRing A := hf.commRing
  Legal τ ∧ AtCut hf E Q τ ∧ test hf B τ Q ≤ 4

theorem induced_order (ha : finrank K A ≤ 3) (h : Walk (cutRank T) 4 J Y w)
    (hb : B ∈ W.candidates) {τ : Kind K A} (ht : letI : CommRing A := hf.commRing; Legal τ)
    (hs : ∀ u, B ∈ openBlocks G (cutAt J w u) → test hf B τ (cutAt J w u) ≤ 4) :
    Internal hf B τ (w.filter (· ∈ B)) := by
  obtain ⟨hn,he⟩ := W.induced h hb
  refine of_interior hf ha ht hn he ?_
  intro j hj hj'
  obtain ⟨u,_,_,hu,eq⟩ := W.induced_cut h hb hj hj'
  rw [← eq,test_inter]
  exact hs u hu

variable [Infinite K]

theorem opening (ht : T ≠ 0) (hw : Witness T L R S) (hg : G ⊆ F)
    (hd : E ⊆ F) (hlr : W.left ∪ W.right ⊆ E) (hB : B ∈ E)
    (h : Walk (cutRank T) 4 J Y w) (hb : B ∈ W.candidates)
    (ho : B ∈ openBlocks G (cutAt J w t)) :
    ∃ τ, Passes hf E B (cutAt J w t) τ := by
  let : CommRing A := hf.commRing
  let Q := cutAt J w t
  let f := Window.context p A E Q
  obtain ⟨a,_⟩ := Function.ne_iff.mp ht
  obtain ⟨h₁,h₂⟩ := W.interior hb ho
  have hbnd := W.context_bound hw hf ht rfl hg hd hlr hB h₁.le h₂.le ho
  have hg' := h.2.2.2 t (h₂.le.trans W.last)
  have hdim : finrank K (space f) + 1 ≤ 4 := hbnd.1.trans (hbnd.2.trans hg')
  have hfaith := action_faithful (Window.context_separates hf E Q a)
  obtain ⟨τ,hτ,he⟩ := classify (M := space f) (action f) hfaith hf.lower (by omega)
  have hh : AtCut hf E Q τ := he
  exact ⟨τ,hτ,hh,(test_frozen hf hh (hd hB)).symm.trans_le (hbnd.2.trans hg')⟩

/-- When the interior stays put, the nonzero residual of this very
split excludes two different character labels. -/
theorem fixed_split (hw : Witness T L R S) (ha : finrank K A = 2)
    (ho : B ∈ openBlocks F Q) {χ ψ : A →ₐ[K] K}
    (hχ : test hf B (.plus χ) Q ≤ 4) (hψ : test hf B (.plus ψ) Q ≤ 4) :
    χ = ψ := by
  let : CommRing A := hf.commRing
  have hb := (mem_openBlocks.mp ho).1
  have hn := Window.value_residual hw hf hb ho
  rw [← block_eq_value hf hb] at hn
  have hr := residual_rank K (block hf B Q) (block_base hf B Q) hn
  rw [ha] at hr
  exact same_character _ ha (block_base hf B Q) hr hχ hψ

/-- If one axis moves inside B, the specialized context does not
change. If it moves outside B, the split does not change. -/
theorem adjacent (hw : Witness T L R S) (ha : finrank K A = 2)
    (hg : G ⊆ F) (hB : B ∈ E) (ht : t < w.length)
    (ho : B ∈ openBlocks G (cutAt J w t)) {χ ψ : A →ₐ[K] K}
    (hχ : Passes hf E B (cutAt J w t) (.plus χ))
    (hψ : Passes hf E B (cutAt J w (t+1)) (.plus ψ)) : χ = ψ := by
  let : CommRing A := hf.commRing
  rcases Window.step ht B J with he | he
  · have h' := hψ.2.2
    rw [← test_inter hf B,he,test_inter] at h'
    exact fixed_split hf hw ha (Window.open_subset hg _ ho) hχ.2.2 h'
  have h' := hψ.2.1
  unfold AtCut at h'
  rw [context_eq p A hB (hw.tight (hf.subset (hg (mem_openBlocks.mp ho).1))) he] at h'
  let f := Window.context p A E (cutAt J w t)
  have eq := unique_two (K := K) (A := A) (M := space f) (χ := χ) (ψ := ψ) (action f)
  have e := hχ.2.1
  unfold AtCut at e
  dsimp only at e h'
  exact eq e h'

end TTOrder.Selection
