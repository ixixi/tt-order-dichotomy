module

public import TTOrder.Cost.Labels

/-! Adding independent labels increments every proper nonempty cut rank. -/

@[expose] public section
namespace TTOrder

variable {K I : Type} [Field K]

section Matrix

variable {m n m' n' : Type} [Fintype m] [Fintype n]

open Matrix

/-- Rank of the direct sum with an identity matrix of arbitrary size. -/
theorem rank_add_identity (A : Matrix m n K) (t : ℕ) :
    (fromBlocks A 0 0 (1 : Matrix (Fin t) (Fin t) K)).rank = A.rank + t := by
  classical
  let B := fromBlocks A 0 0 (1 : Matrix (Fin t) (Fin t) K)
  apply le_antisymm
  · obtain ⟨a, _, hs, _⟩ := row_basis A
    have hc (x : m) : ∃ c : Fin A.rank → K, ∑ j, c j • A.row (a j) = A.row x := by
      apply (Submodule.mem_span_range_iff_exists_fun K (v := A.row ∘ a)).mp
      rw [hs]
      exact Submodule.subset_span ⟨x, rfl⟩
    choose c he using hc
    let C := Matrix.of c
    let D := A.submatrix a id
    have heq : C * D = A := by
      ext i j
      have h := congrFun (he i) j
      rw [Finset.sum_apply] at h
      exact h
    let U := fromBlocks C 0 0 (1 : Matrix (Fin t) (Fin t) K)
    let V := fromBlocks D 0 0 (1 : Matrix (Fin t) (Fin t) K)
    have hb : B = U * V := by simp [U, V, B, fromBlocks_multiply, heq]
    change B.rank ≤ _
    rw [hb]
    exact (rank_mul_le_left _ _).trans (by simpa using U.rank_le_card_width)
  · obtain ⟨f, g, h⟩ := rank_minor A
    let r := Sum.map f (id : Fin t → Fin t)
    let c := Sum.map g (id : Fin t → Fin t)
    have he : B.submatrix r c = fromBlocks (A.submatrix f g) 0 0 (1 : Matrix (Fin t) (Fin t) K) := by
      ext (x|x) (y|y) <;> rfl
    have hd : (B.submatrix r c).det ≠ 0 := by
      rw [he, det_fromBlocks_zero₂₁, det_one, mul_one]
      exact h
    simpa [rank_of_det_ne_zero hd] using B.rank_submatrix_le r c

/-- Suppressing zero rows and columns preserves rank. -/
theorem rank_supported [Fintype m'] [Fintype n'] (A : Matrix m' n' K)
    (r : m → m') (c : n → n') (hr : Function.Injective r) (hc : Function.Injective c)
    (hs : ∀ i j, A i j ≠ 0 → i ∈ Set.range r ∧ j ∈ Set.range c) :
    A.rank = (A.submatrix r c).rank := by
  classical
  let L : Matrix m' m K := Matrix.of fun i a => if i = r a then 1 else 0
  let R : Matrix n n' K := Matrix.of fun b j => if j = c b then 1 else 0
  have he : A = L * (A.submatrix r c * R) := by
    ext i j
    by_cases hi : i ∈ Set.range r
    · obtain ⟨a, rfl⟩ := hi
      by_cases hj : j ∈ Set.range c
      · obtain ⟨b, rfl⟩ := hj
        simp [L, R, Matrix.mul_apply, hr.eq_iff, hc.eq_iff]
      have hz : A (r a) j = 0 := by
        by_contra hn
        exact hj (hs _ _ hn).2
      have hn (b : n) : j ≠ c b := fun e => hj ⟨b,e.symm⟩
      simp [R, Matrix.mul_apply, hn, hz]
    have hz : A i j = 0 := by
      by_contra hn
      exact hi (hs _ _ hn).1
    have hn (a : m) : i ≠ r a := fun e => hi ⟨a,e.symm⟩
    simp [L, Matrix.mul_apply, hn, hz]
  apply le_antisymm _ (A.rank_submatrix_le r c)
  exact (congrArg Matrix.rank he).trans_le
    ((rank_mul_le_right _ _).trans (rank_mul_le_left _ _))

end Matrix

variable {n : I → ℕ} [DecidableEq I] {S : Finset I} {t : ℕ}

namespace Padding

abbrev Left (n : I → ℕ) (S : Finset I) := fun i : {i // i ∈ S} => n i
abbrev Right (n : I → ℕ) (S : Finset I) := fun i : {i // i ∉ S} => n i

def lhs (S : Finset I) (x : Coord n ⊕ Fin t) : Cells n S ⊕ Fin t :=
  x.map (fun y i => y i) id

def rhs (S : Finset I) (x : Coord n ⊕ Fin t) : OtherCells n S ⊕ Fin t :=
  x.map (fun y i => y i) id

theorem project (x : Coord n ⊕ Fin t) :
    (joinCells (fun i => n i + t) S).symm (padIndex n t x) =
      (padIndex (Left n S) t (lhs S x), padIndex (Right n S) t (rhs S x)) := by
  cases x <;> rfl

theorem combine (u : Coord n ⊕ Fin t) :
    joinCells _ S (padIndex (Left n S) t (lhs S u), padIndex (Right n S) t (rhs S u))
      = padIndex n t u := by
  rw [← project, Equiv.apply_symm_apply]

theorem pad_support (T : Tensor K n)
    (l : Cells (fun i => n i + t) S) (r : OtherCells (fun i => n i + t) S)
    (h : flatten (pad T t) S l r ≠ 0) :
    ∃ x, padIndex (Left n S) t (lhs S x) = l ∧ padIndex (Right n S) t (rhs S x) = r := by
  have hm : joinCells _ S (l,r) ∈ Set.range (padIndex n t) := by
    by_contra hn
    exact h (pad_other T hn)
  obtain ⟨x,hx⟩ := hm
  have he := project (S := S) x
  rw [hx, Equiv.symm_apply_apply] at he
  exact ⟨x, (Prod.mk.inj he.symm).1, (Prod.mk.inj he.symm).2⟩

theorem pad_block (T : Tensor K n) (t : ℕ) (hl : S.Nonempty) (hr : ∃ i, i ∉ S) :
    (flatten (pad T t) S).submatrix (padIndex (Left n S) t) (padIndex (Right n S) t)
      = Matrix.fromBlocks (flatten T S) 0 0 (1 : Matrix (Fin t) (Fin t) K) := by
  let : Nonempty I := ⟨hl.choose⟩
  let : Nonempty {i // i ∈ S} := ⟨⟨hl.choose, hl.choose_spec⟩⟩
  let : Nonempty {i // i ∉ S} := ⟨⟨hr.choose, hr.choose_spec⟩⟩
  have hz (a : Cells n S ⊕ Fin t) (b : OtherCells n S ⊕ Fin t)
      (hne : ∀ x : Coord n ⊕ Fin t, lhs S x = a → rhs S x ≠ b) :
      flatten (pad T t) S (padIndex (Left n S) t a) (padIndex (Right n S) t b) = 0 := by
    by_contra he
    obtain ⟨x,h1,h2⟩ := pad_support T _ _ he
    exact hne x (padIndex_injective _ _ h1) (padIndex_injective _ _ h2)
  have hold (x : Coord n ⊕ Fin t) :
      flatten (pad T t) S (padIndex (Left n S) t (lhs S x))
        (padIndex (Right n S) t (rhs S x)) = Sum.elim T (fun _ => 1) x := by
    have h := congrArg (pad T t) (combine (S := S) x)
    exact h.trans (pad_apply T _ x)
  ext (a|a) (b|b)
  · have h := hold (.inl (joinCells n S (a,b)))
    change _ = T (joinCells n S (a,b)) at h
    have he := (joinCells n S).symm_apply_apply (a,b)
    have h1 : lhs S (Sum.inl (β := Fin t) (joinCells n S (a,b))) = .inl a :=
      congrArg Sum.inl (congrArg Prod.fst he)
    have h2 : rhs S (Sum.inl (β := Fin t) (joinCells n S (a,b))) = .inl b :=
      congrArg Sum.inl (congrArg Prod.snd he)
    rw [h1,h2] at h
    exact h
  · exact hz _ _ (by rintro (x|x) <;> simp [lhs,rhs])
  · exact hz _ _ (by rintro (x|x) <;> simp [lhs,rhs])
  · rw [Matrix.fromBlocks_apply₂₂, Matrix.one_apply]
    by_cases h : a = b
    · subst b; rw [ite_eq_left rfl]; exact hold (.inr a)
    · rw [ite_eq_right h]
      exact hz _ _ (by rintro (x|x) <;> simp [lhs,rhs]; rintro rfl; exact h)

end Padding

variable [Fintype I]

theorem rank_pad (T : Tensor K n) (t : ℕ) (hl : S.Nonempty) (hr : ∃ i, i ∉ S) :
    cutRank (pad T t) S = cutRank T S + t := by
  let : Nonempty {i // i ∈ S} := ⟨⟨hl.choose, hl.choose_spec⟩⟩
  let : Nonempty {i // i ∉ S} := ⟨⟨hr.choose, hr.choose_spec⟩⟩
  unfold cutRank
  rw [rank_supported _ (padIndex (Padding.Left n S) t) (padIndex (Padding.Right n S) t)
    (padIndex_injective _ _) (padIndex_injective _ _) ?_, Padding.pad_block T t hl hr,
    rank_add_identity]
  intro i j h
  obtain ⟨x, h1, h2⟩ := Padding.pad_support T i j h
  exact ⟨⟨_,h1⟩,⟨_,h2⟩⟩


theorem rank_pad_prefix (T : Tensor K n) (t : ℕ) {w : List I} (hn : w.Nodup)
    {j : ℕ} (hj : 0 < j) (hu : j < w.length) :
    cutRank (pad T t) (w.take j).toFinset = cutRank T (w.take j).toFinset + t := by
  apply rank_pad
  · apply Finset.card_pos.mp
    rw [List.toFinset_card_of_nodup (hn.sublist (List.take_sublist _ _)),
      List.length_take_of_le hu.le]
    exact hj
  · have h : (w.take j ++ w.drop j).Nodup := by simpa using hn
    exact ⟨w[j], fun hx => List.disjoint_left.mp h.disjoint (List.mem_toFinset.mp hx)
      (by rw [List.drop_eq_getElem_cons hu]; exact List.mem_cons_self)⟩

theorem fits_pad (T : Tensor K n) (t b : ℕ) (w : List I) :
    Fits (pad T t) (b+t) w ↔ Fits T b w := by
  constructor
  · rintro ⟨hn, hu, h⟩
    refine ⟨hn, hu, fun j hj ht => ?_⟩
    exact Nat.le_of_add_le_add_right ((rank_pad_prefix T t hn hj ht).symm.trans_le (h j hj ht))
  · rintro ⟨hn, hu, h⟩
    exact ⟨hn, hu, fun j hj ht =>
      (rank_pad_prefix T t hn hj ht).trans_le (Nat.add_le_add_right (h j hj ht) _)⟩

theorem hasOrder_pad (T : Tensor K n) (t b : ℕ) :
    HasOrder (pad T t) (b+t) ↔ HasOrder T b :=
  exists_congr (fits_pad T t b)

end TTOrder
