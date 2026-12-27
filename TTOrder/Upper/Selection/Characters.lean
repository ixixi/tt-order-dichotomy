module

public import TTOrder.Upper.Selection.Kind

/-! Distinct characters split the regular module into two lines. A cut
with a nonzero residual cannot pass both size-three character tests. -/

@[expose] public section
namespace TTOrder.Selection

open Module Matrix Frozen

variable {K A U V : Type} [Field K] [CommRing A] [Algebra K A]
  [FiniteDimensional K A] {χ ψ : A →ₐ[K] K}

theorem character_coordinates (ha : finrank K A = 2) (hne : χ ≠ ψ) :
    ∃ e : A ≃ₗ[K] (K × K), ∀ a, e a = (χ a, ψ a) := by
  let g := χ.toLinearMap.prod ψ.toLinearMap
  have h : ∃ x, χ x ≠ ψ x := by
    by_contra! he
    exact hne (AlgHom.ext he)
  obtain ⟨x,hx⟩ := h
  have hsurj : Function.Surjective g := by
    rintro ⟨u,v⟩
    let w := (u - v) / (χ x - ψ x)
    refine ⟨w • x + (v - w * ψ x) • (1 : A),?_⟩
    have hw : w * χ x - w * ψ x = u - v := by
      rw [← mul_sub,div_mul_cancel₀ _ (sub_ne_zero.mpr hx)]
    change (χ _, ψ _) = _
    simp only [map_add,map_smul,map_one,smul_eq_mul,mul_one]
    apply Prod.ext
    · change w * χ x + (v - w * ψ x) = u
      rw [← add_sub_assoc,add_comm _ v,add_sub_assoc,hw,add_sub_cancel]
    · simp
  have hinj := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (show finrank K A = finrank K (K × K) by rw [ha, finrank_prod, finrank_self])).mpr hsurj
  exact ⟨LinearEquiv.ofBijective g ⟨hinj,hsurj⟩,fun _ => rfl⟩

variable [Fintype U] [Fintype V] (f : U → V → A)

theorem split_rank (ha : finrank K A = 2) (hne : χ ≠ ψ) :
    regularRank K f = charRank χ f + charRank ψ f := by
  obtain ⟨e,he⟩ := character_coordinates ha hne
  let d := Basis.singleton PUnit K
  let F := fun i j => Algebra.lmul K K (χ (f i j))
  let G := fun i j => Algebra.lmul K K (ψ (f i j))
  have eq := equiv_rank (finBasis K A) (d.prod d) e
    (fun i j => Algebra.lmul K A (f i j)) (fun i j => (F i j).prodMap (G i j)) (by
      intro i j a
      rw [he,he]
      simp [F,G])
  rw [prod_rank] at eq
  exact eq.symm.trans (congrArg₂ (· + ·) (line_rank fun i j => χ (f i j))
    (line_rank fun i j => ψ (f i j)))

omit [FiniteDimensional K A] [Fintype U] in
theorem char_pos (χ : A →ₐ[K] K) {x : U} {y : V} (he : f x y = 1) :
    1 ≤ charRank χ f := by
  let P := Matrix.of fun i j => χ (f i j)
  have eq : P.submatrix (fun _ : Unit => x) (fun _ : Unit => y) = 1 := by
    ext i j
    simp [P,he,Subsingleton.elim i j]
  have h := P.rank_submatrix_le (fun _ : Unit => x) (fun _ : Unit => y)
  rw [eq,rank_one,Fintype.card_unit] at h
  exact h

theorem character_ranks (ha : finrank K A = 2) (hne : χ ≠ ψ) :
    rank f (.plus χ) = 2 * charRank χ f + charRank ψ f ∧
    rank f (.plus ψ) = charRank χ f + 2 * charRank ψ f := by
  simp only [rank,split_rank f ha hne]
  omega

theorem two_tests {s₁ s₂ : ℕ} (h₁ : 1 ≤ s₁) (h₂ : 1 ≤ s₂)
    (h : 2*s₁ + s₂ ≤ 4) (h' : s₁ + 2*s₂ ≤ 4) : s₁ = 1 ∧ s₂ = 1 := by omega

theorem same_character (ha : finrank K A = 2) {x : U} {y : V} (he : f x y = 1)
    (hr : 2 < regularRank K f) (hχ : rank f (.plus χ) ≤ 4) (hψ : rank f (.plus ψ) ≤ 4) :
    χ = ψ := by
  by_contra hne
  obtain ⟨h₁,h₂⟩ := character_ranks f ha hne
  rw [h₁] at hχ
  rw [h₂] at hψ
  obtain ⟨h₁,h₂⟩ := two_tests (char_pos f χ he) (char_pos f ψ he) hχ hψ
  rw [split_rank f ha hne,h₁,h₂] at hr
  omega

omit [Fintype U] in
theorem residual_rank (K : Type) [Field K] {A : Type} [CommRing A] [Algebra K A]
    [FiniteDimensional K A] (f : U → V → A) {x : U} {y : V} (he : f x y = 1)
    (hn : ∃ u v, f u v ≠ f u y * f x v) :
    finrank K A + 1 ≤ regularRank K f := by
  obtain ⟨u,v,huv⟩ := hn
  let c := finBasis K A
  let ρ := (LinearMap.toMatrixAlgEquiv c).toAlgHom.comp (Algebra.lmul K A)
  have hρ : Function.Injective ρ := (LinearMap.toMatrixAlgEquiv c).injective.comp
    Algebra.lmul_injective
  have h := residual_cost ρ hρ f x y (fun _ : Unit => u) (fun _ => v) he
    (fun i j e => (e (Subsingleton.elim _ _)).elim) (fun _ => huv)
  rw [Fintype.card_fin, Fintype.card_unit] at h
  exact h

end TTOrder.Selection
