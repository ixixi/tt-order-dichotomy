module

public import TTOrder.Cost.Oracle.Capped
public import TTOrder.Upper.Components

/-! Detect components in an evaluation field with at least three available
scalars, then solve the factors over the original coefficient field. -/

@[expose] public section
namespace TTOrder

variable {I K E F : Type} [Fintype I] [DecidableEq I] [Field K] [Field E] [Field F]
  {n : I → ℕ} {T : Tensor K n} {a : Coord n} {b : ℕ}

theorem fits_map (φ : K →+* F) (T : Tensor K n) (b : ℕ) (w : List I) :
    Fits (fun x => φ (T x)) b w ↔ Fits T b w := by
  simp only [Fits,cutRank_map]

theorem hasOrder_map (φ : K →+* F) (T : Tensor K n) (b : ℕ) :
    HasOrder (fun x => φ (T x)) b ↔ HasOrder T b :=
  exists_congr (fits_map φ T b)

theorem components_map (ψ : E →+* F) (U : Tensor E n) {S : Finset E} (hs : 2 < S.card) :
    components (fun x => ψ (U x)) = components U := by
  have hc (i : I) : component (fun x => ψ (U x)) i = component U i := by
    ext j
    rw [mem_component,mem_component,SameComponent,SameComponent]
    by_cases he : i = j
    · exact iff_of_true (.inl he) (.inl he)
    · rw [generic_threshold ψ U (by simp [he] : Disjoint ({i} : Finset I) {j}) hs]
  unfold components
  rw [funext hc]

theorem components_descend [Infinite F] (φ : K →+* E) (ψ : E →+* F)
    {S : Finset E} (hs : 2 < S.card) (ha : T a ≠ 0) (hb : 1 ≤ b) :
    HasOrder T b ↔ ∀ C ∈ components (fun x => φ (T x)), HasOrder (axisFactor T a C) b := by
  have hne : (fun x => ψ (φ (T x))) a ≠ 0 :=
    (map_ne_zero_iff (ψ.comp φ) (ψ.comp φ).injective).mpr ha
  rw [← hasOrder_map (ψ.comp φ) T b]
  change HasOrder (fun x => ψ (φ (T x))) b ↔ _
  rw [hasOrder_iff_factors hne hb,components_map ψ (fun x => φ (T x)) hs]
  exact forall_congr' fun C => forall_congr' fun _ =>
    hasOrder_map (ψ.comp φ) (axisFactor T a C) b

end TTOrder
