module

public import TTOrder.Minors

/-! Product contractions. Each axis outside the retained groups has its own
covector. Splitting the same sum at any intermediate cut gives a rank bound. -/

@[expose] public section
namespace TTOrder

variable {I K : Type} {n : I → ℕ} [DecidableEq I]

abbrev OtherCells (n : I → ℕ) (S : Finset I) := (i : {i // i ∉ S}) → Fin (n i)

def joinCells (n : I → ℕ) (S : Finset I) :
    Cells n S × OtherCells n S ≃ Coord n where
  toFun xy i := if h : i ∈ S then xy.1 ⟨i, h⟩ else xy.2 ⟨i, h⟩
  invFun a := (fun i => a i, fun i => a i)
  left_inv xy := by
    apply Prod.ext
    · funext i; exact dite_eq_left i.property
    · funext i; exact dite_eq_right i.property
  right_inv a := by
    funext i
    by_cases h : i ∈ S <;> simp [h]

variable [Field K] {L R S : Finset I}

abbrev Covectors (K : Type) (n : I → ℕ) := (i : I) → Fin (n i) → K

/-- A retained axis uses a coordinate covector, the others use z. -/
def weight (L : Finset I) (x : Cells n L) (z : Covectors K n) (i : I) (v : Fin (n i)) : K :=
  if h : i ∈ L then (if v = x ⟨i, h⟩ then 1 else 0) else z i v

variable [Fintype I]

def contracted (T : Tensor K n) (L R : Finset I) (_ : Disjoint L R)
    (z : Covectors K n) : Matrix (Cells n L) (Cells n R) K :=
  Matrix.of fun l r => ∑ x : Coord n, T x * ∏ i,
    weight L l (weight R r z) i (x i)

def leftWeights (S L : Finset I) (z : Covectors K n) : Matrix (Cells n L) (Cells n S) K :=
  Matrix.of fun l x => ∏ i : {i // i ∈ S}, weight L l z i (x i)

def rightWeights (S R : Finset I) (z : Covectors K n) : Matrix (OtherCells n S) (Cells n R) K :=
  Matrix.of fun y r => ∏ i : {i // i ∉ S}, weight R r z i (y i)

/-- Contractions cannot mix opposite sides of a separating cut. -/
theorem contracted_eq_mul (T : Tensor K n) (hd : Disjoint L R) (z : Covectors K n)
    (hl : L ⊆ S) (hr : Disjoint S R) :
    contracted T L R hd z = leftWeights S L z * (flatten T S * rightWeights S R z) := by
  ext l r
  rw [contracted, Matrix.of_apply, ← (joinCells n S).sum_comp, Fintype.sum_prod_type,
    Matrix.mul_apply]
  apply Finset.sum_congr rfl
  intro x _
  rw [Matrix.mul_apply, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro y _
  rw [← Fintype.prod_subtype_mul_prod_subtype (fun i => i ∈ S)]
  have hleft : (∏ i : {i // i ∈ S},
      weight L l (weight R r z) i (joinCells n S (x,y) i)) = leftWeights S L z l x := by
    apply Finset.prod_congr rfl
    intro i _
    have hn := Finset.disjoint_left.mp hr i.property
    simp [weight, joinCells, i.property, hn]
  have hright : (∏ i : {i // i ∉ S},
      weight L l (weight R r z) i (joinCells n S (x,y) i)) = rightWeights S R z y r := by
    apply Finset.prod_congr rfl
    intro i _
    have hn : i.val ∉ L := fun h => i.property (hl h)
    simp [weight, joinCells, i.property, hn]
  rw [Subsingleton.elim (Subtype.fintype (fun i => i ∈ S)) (Finset.Subtype.fintype S)]
  exact (congrArg (fun u => T (joinCells n S (x,y)) * u) (congrArg₂ (· * ·) hleft hright)).trans
    (mul_left_comm _ _ _)

theorem contracted_rank_le (T : Tensor K n) (hd : Disjoint L R) (z : Covectors K n)
    (hl : L ⊆ S) (hr : Disjoint S R) :
    (contracted T L R hd z).rank ≤ cutRank T S := by
  rw [contracted_eq_mul T hd z hl hr]
  exact (Matrix.rank_mul_le_right ..).trans (Matrix.rank_mul_le_left ..)

theorem contracted_rank_le_map {F : Type} [Field F] (φ : K →+* F) (T : Tensor K n)
    (hd : Disjoint L R) (z : Covectors F n) (hl : L ⊆ S) (hr : Disjoint S R) :
    (contracted (fun x => φ (T x)) L R hd z).rank ≤ cutRank T S :=
  (contracted_rank_le _ hd z hl hr).trans_eq (cutRank_map T S φ)

end TTOrder
