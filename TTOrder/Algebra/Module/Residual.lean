module

public import TTOrder.Algebra.Module.Lift

/-! The extra rank is witnessed by a minor of size r+t. Its upper-left
block is the identity, and elimination leaves one nonzero scalar for
each of the t varying blocks. -/

@[expose] public section
namespace TTOrder.Frozen

open Matrix Module Submodule

variable {K A U V I S : Type} [Field K] [CommRing A] [Algebra K A]

private theorem diagonal_cost [Fintype S] [DecidableEq S] [Fintype I] [DecidableEq I]
    (B : Matrix S I K) (C : Matrix I S K) (D : Matrix I I K)
    (he : ∀ i j, i ≠ j → D i j = (C * B) i j)
    (hd : ∀ i, D i i ≠ (C * B) i i) :
    Fintype.card S + Fintype.card I ≤ (fromBlocks 1 B C D).rank := by
  let E := fromBlocks (1 : Matrix S S K) (0 : Matrix S I K) (-C) 1
  let d (i : I) := D i i - (C * B) i i
  have hs : -(C * B) + D = diagonal d := by
    ext i j
    by_cases h : i = j
    · subst j
      simp [d,sub_eq_add_neg,add_comm]
    · simp [diagonal_apply_ne _ h,he i j h]
  have hn : (E * fromBlocks 1 B C D).det ≠ 0 := by
    unfold E
    rw [fromBlocks_multiply]
    simp only [Matrix.one_mul,Matrix.mul_one,Matrix.zero_mul,add_zero,neg_add_cancel,
      Matrix.neg_mul,hs,det_fromBlocks_zero₂₁,det_one,one_mul,det_diagonal]
    exact Finset.prod_ne_zero_iff.mpr fun i _ => sub_ne_zero.mpr (hd i)
  have h := rank_mul_le_right E (fromBlocks 1 B C D)
  rwa [rank_of_det_ne_zero hn,Fintype.card_sum] at h

/-- In a faithful representation, cross entries multiply through the base
point and each nonvanishing residual supplies a new rank direction. -/
theorem residual_cost [Fintype I] [Fintype S] [DecidableEq S] [Fintype V]
    (ρ : A →ₐ[K] Matrix S S K) (hρ : Function.Injective ρ) (F : U → V → A)
    (u : U) (v : V) (x : I → U) (y : I → V) (h : F u v = 1)
    (he : ∀ i j, i ≠ j → F (x i) (y j) = F (x i) v * F u (y j))
    (hd : ∀ i, F (x i) (y i) ≠ F (x i) v * F u (y i)) :
    Fintype.card S + Fintype.card I ≤ (blocks fun a b => ρ (F a b)).rank := by
  classical
  have hn (i : I) : ∃ l r, ρ (F (x i) (y i)) l r ≠ (ρ (F (x i) v) * ρ (F u (y i))) l r := by
    by_contra! hn'
    apply hd i
    apply hρ
    rw [map_mul]
    exact Matrix.ext hn'
  choose l r hl using hn
  let B := Matrix.of fun s i => ρ (F u (y i)) s (r i)
  let C := Matrix.of fun i s => ρ (F (x i) v) (l i) s
  let D := Matrix.of fun i j => ρ (F (x i) (y j)) (l i) (r j)
  have hcross (i j) (hne : i ≠ j) : D i j = (C * B) i j := by
    change ρ (F (x i) (y j)) (l i) (r j) = _
    rw [he i j hne,map_mul]
    rfl
  have hdiag (i) : D i i ≠ (C * B) i i := hl i
  refine (diagonal_cost B C D hcross hdiag).trans ?_
  let row : S ⊕ I → U × S := Sum.elim (fun s => (u,s)) (fun i => (x i,l i))
  let col : S ⊕ I → V × S := Sum.elim (fun s => (v,s)) (fun i => (y i,r i))
  have e : fromBlocks 1 B C D = (blocks fun a b => ρ (F a b)).submatrix row col := by
    ext (s|i) (t|j)
    · change (1 : Matrix S S K) s t = ρ (F u v) s t
      rw [h,map_one]
    all_goals rfl
  rw [e]
  exact Matrix.rank_submatrix_le ..

variable {X Y L R : Type} [Fintype I] [DecidableEq I] {B D : I → Type}

/-- Restoring all indexed blocks at the same cut. Each indexed block
takes values in the chosen algebra, and the indices on either side may
depend on the block. -/
def restored (F : ∀ i, B i → D i → A) (u : ∀ i, B i) (v : ∀ i, D i) : A :=
  ∏ i, F i (u i) (v i)

omit [DecidableEq I] in
private theorem restored_single (F : ∀ i, B i → D i → A) (u : ∀ i, B i) (v : ∀ i, D i)
    (i : I) (h : ∀ j, j ≠ i → F j (u j) (v j) = 1) :
    restored F u v = F i (u i) (v i) :=
  Finset.prod_eq_single_of_mem i (Finset.mem_univ i) (fun j _ => h j)

theorem restored_cost [∀ i, Fintype (D i)] [Fintype S] [DecidableEq S]
    (ρ : A →ₐ[K] Matrix S S K) (hρ : Function.Injective ρ)
    (F : ∀ i, B i → D i → A) (u : ∀ i, B i) (v : ∀ i, D i)
    (h : ∀ i, F i (u i) (v i) = 1)
    (hd : ∀ i, ∃ a b, F i a b ≠ F i a (v i) * F i (u i) b) :
    Fintype.card S + Fintype.card I ≤ (blocks fun x y => ρ (restored F x y)).rank := by
  choose a b he using hd
  let x (i : I) := Function.update u i (a i)
  let y (i : I) := Function.update v i (b i)
  apply residual_cost ρ hρ (restored F) u v x y
  · exact Finset.prod_eq_one fun i _ => h i
  · intro i j hij
    unfold restored
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro k _
    by_cases hk : k = i
    · subst k
      simp [y,hij,h]
    · simp [x,hk,h]
  · intro i
    rw [restored_single _ _ _ i (fun j hj => by simp [x,y,hj,h]),
      restored_single _ _ _ i (fun j hj => by simp [x,hj,h]),
      restored_single _ _ _ i (fun j hj => by simp [y,hj,h])]
    simpa only [x,y,Function.update_self] using he i

/-- The original cut, with the frozen groups present, pays at least
one rank per restored block above its rank at the base evaluations. -/
theorem additional_rank [FiniteDimensional K A] [Fintype X] [Fintype Y]
    [Fintype L] [Fintype R] [∀ i, Fintype (B i)] [∀ i, Fintype (D i)]
    {f : X → Y → Dual K A} (hs : Separates f) {p : L → A} {q : R → A}
    (hp : span K (Set.range p) = ⊤) (hq : span K (Set.range q) = ⊤)
    (F : ∀ i, B i → D i → A) (u : ∀ i, B i) (v : ∀ i, D i)
    (h : ∀ i, F i (u i) (v i) = 1)
    (hd : ∀ i, ∃ a b, F i a b ≠ F i a (v i) * F i (u i) b) :
    (matrix f p q 1).rank + Fintype.card I ≤
      (blocks fun x y => matrix f p q (restored F x y)).rank := by
  rw [open_lift_eq f hp hq,rank_eq f hp hq]
  simpa only [Fintype.card_fin] using
    restored_cost (coordinates f) (coordinates_faithful hs) F u v h hd

end TTOrder.Frozen
