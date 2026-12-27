module

public import TTOrder.Algebra.Module.Columns
public import TTOrder.Upper.Components.Rank

/-! A basis of the frozen column space yields a matrix representation.
Opening a block amounts to replacing each scalar by its action and
applying the same injective and surjective maps to every block. -/

@[expose] public section
namespace TTOrder.Frozen

open Matrix Module Submodule

variable {K A X Y L R U V : Type} [Field K] [CommRing A] [Algebra K A]
  {m n r : Type}

def blocks (F : U → V → Matrix m n K) : Matrix (U × m) (V × n) K :=
  Matrix.of fun u v => F u.1 v.1 u.2 v.2

private theorem blocks_left [Fintype U] [DecidableEq U] [Fintype r]
    (P : Matrix m r K) (F : U → V → Matrix r n K) :
    blocks (fun i j => P * F i j) = kronecker (1 : Matrix U U K) P * blocks F := by
  ext ⟨i,x⟩ ⟨j,y⟩
  simp [blocks,Matrix.mul_apply,kronecker,Fintype.sum_prod_type,Matrix.one_apply]

private theorem blocks_right [Fintype V] [DecidableEq V] [Fintype r]
    (Q : Matrix r n K) (F : U → V → Matrix m r K) :
    blocks (fun i j => F i j * Q) = blocks F * kronecker (1 : Matrix V V K) Q := by
  ext ⟨i,x⟩ ⟨j,y⟩
  simp [blocks,Matrix.mul_apply,kronecker,Fintype.sum_prod_type,Matrix.one_apply]

/-- Full-column and full-row multipliers preserve the rank of a block cut. -/
theorem blocks_rank [Fintype U] [Fintype V] [Fintype m] [Fintype n] [Fintype r]
    (P : Matrix m r K) (Q : Matrix r n K) (hP : P.rank = Fintype.card r)
    (hQ : Q.rank = Fintype.card r) (F : U → V → Matrix r r K) :
    (blocks (fun i j => P * F i j * Q)).rank = (blocks F).rank := by
  classical
  rw [blocks_right,blocks_left]
  let H := kronecker (1 : Matrix U U K) P
  let G := kronecker (1 : Matrix V V K) Q
  have h := rank_mul_ge H (blocks F)
  have g := rank_mul_ge (H * blocks F) G
  have hu : H.rank = Fintype.card (U × r) := by
    rw [Fintype.card_prod,← hP,← rank_one (R := K),← rank_kronecker]
  have hv : G.rank = Fintype.card (V × r) := by
    rw [Fintype.card_prod,← hQ,← rank_one (R := K),← rank_kronecker]
  refine le_antisymm ((rank_mul_le_left ..).trans (rank_mul_le_right ..)) ?_
  change (blocks F).rank ≤ (H * blocks F * G).rank
  omega

local instance (f : X → Y → Dual K A) : Module.Free K (space f) :=
  Module.Free.of_divisionRing K (space f)

variable [FiniteDimensional K A] [Fintype X]

noncomputable def coordinates (f : X → Y → Dual K A) :
    A →ₐ[K] Matrix (Fin (finrank K (space f))) (Fin (finrank K (space f))) K :=
  (LinearMap.toMatrixAlgEquiv (finBasis K (space f))).toAlgHom.comp (action f)

theorem coordinates_faithful {f : X → Y → Dual K A} (hs : Separates f) :
    Function.Injective (coordinates f) :=
  (LinearMap.toMatrixAlgEquiv (finBasis K (space f))).injective.comp (action_faithful hs)

variable [Fintype Y] [Fintype R] {p : L → A} {q : R → A}

/-- The P and Q here work simultaneously for every inserted element. -/
theorem factorization (f : X → Y → Dual K A) (hp : span K (Set.range p) = ⊤)
    (hq : span K (Set.range q) = ⊤) :
    ∃ (P : Matrix (L × X) (Fin (finrank K (space f))) K)
      (Q : Matrix (Fin (finrank K (space f))) (R × Y) K),
      P.rank = finrank K (space f) ∧ Q.rank = finrank K (space f) ∧
      ∀ a, matrix f p q a = P * coordinates f a * Q := by
  let b := finBasis K (space f)
  let P := Matrix.of fun i j => read f p (b j) i
  let Q := Matrix.of fun i j => b.repr (inputs f q j) i
  have he (a : A) : matrix f p q a = P * coordinates f a * Q := by
    rw [Matrix.mul_assoc]
    have hc (j : R × Y) : (coordinates f a * Q).col j =
        ⇑(b.repr (action f a (inputs f q j))) :=
      LinearMap.toMatrix_mulVec_repr b b (action f a) (inputs f q j)
    ext i j
    rw [matrix_apply,Matrix.mul_apply]
    have hs := congrArg (fun w => read f p w i) (b.sum_repr (action f a (inputs f q j)))
    rw [map_sum,Finset.sum_apply] at hs
    refine hs.symm.trans (Finset.sum_congr rfl fun s _ => ?_)
    change read f p (_ • b s) i = read f p (b s) i * (coordinates f a * Q).col j s
    rw [map_smul,Pi.smul_apply,smul_eq_mul,hc,mul_comm]
  have ht := rank_eq f hp hq
  rw [he 1,map_one,Matrix.mul_one] at ht
  refine ⟨P,Q,le_antisymm ?_ (ht.symm.trans_le (rank_mul_le_left ..)),
    le_antisymm ?_ (ht.symm.trans_le (rank_mul_le_right ..)),he⟩
  · exact P.rank_le_card_width.trans_eq (Fintype.card_fin _)
  · exact Q.rank_le_card_height.trans_eq (Fintype.card_fin _)

/-- The exact rank formula for any open block, with both physical and
matrix indices placed on their original sides. -/
theorem open_lift_eq [Fintype L] [Fintype U] [Fintype V] (f : X → Y → Dual K A)
    (hp : span K (Set.range p) = ⊤) (hq : span K (Set.range q) = ⊤)
    (F : U → V → A) :
    (blocks fun i j => matrix f p q (F i j)).rank =
      (blocks fun i j => coordinates f (F i j)).rank := by
  obtain ⟨P,Q,hP,hQ,he⟩ := factorization f hp hq
  simp only [he]
  exact blocks_rank P Q (by simpa using hP) (by simpa using hQ)
    (fun i j => coordinates f (F i j))

end TTOrder.Frozen
