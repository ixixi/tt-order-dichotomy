module

public import TTOrder.Upper.Auxiliary.Coordinates

/-! The two tests of size three are represented by explicit matrices.
The direct sum uses the same character as the selected type. -/

@[expose] public section
namespace TTOrder.Auxiliary

open Module Selection

/-- The transposed test can reuse the regular search by reversal. -/
inductive Three (K A : Type) [Field K] [Ring A] [Algebra K A] where
  | regular (h : finrank K A = 3)
  | plus (χ : A →ₐ[K] K) (h : finrank K A = 2)

namespace Three

variable {K A : Type} [Field K] [Ring A] [Algebra K A]

def kind : Three K A → Kind K A
  | .regular _ => .regular
  | .plus χ _ => .plus χ

variable [FiniteDimensional K A]

noncomputable def onBasis {M ι : Type} [AddCommGroup M] [Module K M] [Fintype ι]
    (b : Basis ι K M) (h : Fintype.card ι = 3) (f : End K M) : Mat K :=
  let c := b.reindex (Fintype.equivFinOfCardEq h)
  LinearMap.toMatrix c c f

noncomputable def matrix : Three K A → A → Mat K
  | .regular h, a => onBasis (finBasis K A) (by simp [h]) (Algebra.lmul K A a)
  | .plus χ h, a =>
    onBasis ((finBasis K A).prod (Basis.singleton PUnit K)) (by simp [h])
      ((Algebra.lmul K A a).prodMap (Algebra.lmul K K (χ a)))

@[simp] theorem matrix_one (t : Three K A) : t.matrix 1 = 1 := by
  cases t <;> simp only [matrix,onBasis,map_one,LinearMap.prodMap_one,LinearMap.toMatrix_one]

end Three

namespace Three

variable {K A U V : Type} [Field K] [CommRing A] [Algebra K A]
  [FiniteDimensional K A] [Fintype U] [Fintype V]

omit [FiniteDimensional K A] in
theorem legal (t : Three K A) : Legal t.kind := by
  cases t with
  | regular _ => trivial
  | plus _ h => exact h

private theorem onBasis_rank {M ι : Type} [AddCommGroup M] [Module K M]
    [Fintype ι] [DecidableEq ι] (b : Basis ι K M) (h : Fintype.card ι = 3)
    (f : U → V → End K M) :
    (Frozen.blocks fun x y => onBasis b h (f x y)).rank = testRank b f :=
  equiv_rank b (b.reindex (Fintype.equivFinOfCardEq h)) (LinearEquiv.refl K M) f f
    (fun _ _ _ => rfl)

theorem matrix_rank (t : Three K A) (f : U → V → A) :
    (Frozen.blocks fun x y => t.matrix (f x y)).rank = rank f t.kind := by
  cases t with
  | regular h =>
    exact onBasis_rank (finBasis K A) (by simp [h]) (fun i j => Algebra.lmul K A (f i j))
  | plus χ h =>
    let b := finBasis K A
    let c := Basis.singleton PUnit K
    let F := fun i j => Algebra.lmul K A (f i j)
    let G := fun i j => Algebra.lmul K K (χ (f i j))
    have he := onBasis_rank (b.prod c) (by simp [h]) (fun i j => (F i j).prodMap (G i j))
    rw [prod_rank] at he
    exact he.trans (congrArg (testRank b F + ·) (line_rank (fun i j => χ (f i j))))

end Three
end TTOrder.Auxiliary
