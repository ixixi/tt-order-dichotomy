module

public import TTOrder.Upper.Selection.Ranks

/-! The three forms in the orbit classification. A character is part
of the label, so it cannot be changed by identifying the two algebras. -/

@[expose] public section
namespace TTOrder.Selection

open Module Matrix Frozen

inductive Kind (K A : Type) [Field K] [Ring A] [Algebra K A] where
  | regular
  | plus (χ : A →ₐ[K] K)
  | dual

variable {K A M U V : Type} [Field K] [CommRing A] [Algebra K A]
  [AddCommGroup M] [Module K M]

/-- In the square-zero case the transposed action has a separate label. -/
def Legal : Kind K A → Prop
  | .regular => True
  | .plus _ => finrank K A = 2
  | .dual => finrank K A = 3 ∧ ∃ χ : A →ₐ[K] K, SquareZeroPlane χ

def Realizes (ρ : A →ₐ[K] End K M) : Kind K A → Prop
  | .regular => IsRegular ρ
  | .plus χ => IsRegularPlus ρ χ
  | .dual => IsDualRegular ρ

theorem classify [FiniteDimensional K M] (ρ : A →ₐ[K] End K M) (hρ : Function.Injective ρ)
    (ha : 2 ≤ finrank K A) (hm : finrank K M ≤ 3) :
    ∃ t : Kind K A, Legal t ∧ Realizes ρ t := by
  rcases faithful_classification ρ hρ ha hm with
    ⟨_,_,h⟩ | ⟨h,_,χ,hχ⟩ | ⟨h,_,h' | ⟨hd,hs⟩⟩
  · exact ⟨.regular,trivial,h⟩
  · exact ⟨.plus χ,h,hχ⟩
  · exact ⟨.regular,trivial,h'⟩
  · exact ⟨.dual,⟨h,hs⟩,hd⟩


/-- For two-dimensional algebras character labels are unique whenever
the context is kept fixed. -/
theorem unique_two [FiniteDimensional K M] (ρ : A →ₐ[K] End K M)
    {χ ψ : A →ₐ[K] K} (hχ : Realizes ρ (.plus χ)) (hψ : Realizes ρ (.plus ψ)) :
    χ = ψ := regular_plus_character_unique ρ hχ hψ

variable [FiniteDimensional K A]

noncomputable def regularRank (K : Type) [Field K] {A : Type} [CommRing A] [Algebra K A]
    [FiniteDimensional K A] (f : U → V → A) :=
  testRank (finBasis K A) fun u v => Algebra.lmul K A (f u v)

noncomputable def charRank (χ : A →ₐ[K] K) (f : U → V → A) :=
  (Matrix.of fun u v => χ (f u v)).rank

noncomputable def rank (f : U → V → A) : Kind K A → ℕ
  | .regular => regularRank K f
  | .plus χ => regularRank K f + charRank χ f
  | .dual => regularRank K (Function.swap f)

variable [Fintype U] [Fintype V]

/-- Compute each test on a concrete representation. In particular,
the dual exchanges the two physical sides of the regular test. -/
theorem realized_rank {ι : Type} [Fintype ι] [DecidableEq ι]
    (b : Basis ι K M) (ρ : A →ₐ[K] End K M) {t : Kind K A} (ht : Realizes ρ t)
    (f : U → V → A) :
    testRank b (fun i j => ρ (f i j)) = rank f t := by
  let c := finBasis K A
  let d := Basis.singleton PUnit K
  cases t with
  | regular =>
    obtain ⟨e,he⟩ := ht
    exact equiv_rank c b e (fun i j => Algebra.lmul K A (f i j))
      (fun i j => ρ (f i j)) (fun i j => he _)
  | plus χ =>
    obtain ⟨e,he⟩ := ht
    let F := fun i j => Algebra.lmul K A (f i j)
    let G := fun i j => Algebra.lmul K K (χ (f i j))
    have eq := equiv_rank (c.prod d) b e (fun i j => (F i j).prodMap (G i j))
      (fun i j => ρ (f i j)) (fun i j ⟨a,r⟩ => he _ a r)
    rw [eq,prod_rank]
    exact congrArg (testRank c F + ·) (line_rank (fun i j => χ (f i j)))
  | dual =>
    obtain ⟨e,he⟩ := ht
    let F := fun i j => dualRegularAction (K := K) (f i j)
    have eq : testRank c.dualBasis F = testRank b (fun i j => ρ (f i j)) :=
      equiv_rank b c.dualBasis e _ F (fun i j z => LinearMap.ext fun a => (he _ z a).symm)
    rw [← eq]
    let P := blocks fun i j => LinearMap.toMatrix c c (Algebra.lmul K A (f j i))
    have hm : (blocks fun i j => LinearMap.toMatrix c.dualBasis c.dualBasis (F i j)) = Pᵀ := by
      ext ⟨i,x⟩ ⟨j,y⟩
      simp [P,F,blocks,LinearMap.toMatrix_apply]
    exact (congrArg Matrix.rank hm).trans (rank_transpose _)

local instance (X Y : Type) (f : X → Y → Dual K A) : Module.Free K (space f) :=
  Module.Free.of_divisionRing K (space f)

theorem frozen_rank {X Y : Type} [Fintype X] (g : X → Y → Dual K A)
    {t : Kind K A} (ht : Realizes (M := space g) (action g) t) (f : U → V → A) :
    (blocks fun i j => coordinates g (f i j)).rank = rank f t := by
  let b := finBasis K (space g)
  have eq (a : A) : coordinates g a = LinearMap.toMatrix b b (action g a) := by
    ext i j
    change LinearMap.toMatrixAlgEquiv b (action g a) i j = _
    rw [LinearMap.toMatrixAlgEquiv_apply, LinearMap.toMatrix_apply]
  have h := realized_rank (K := K) (U := U) (V := V) (M := space g) (t := t) b (action g) ht f
  unfold testRank at h
  simp only [eq]
  exact h

end TTOrder.Selection
