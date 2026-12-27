module

public import TTOrder.Upper.Auxiliary.Coordinates

/-! The two endpoint axes have rank three and see each other with
partial rank three. One coordinate of each physical axis represents
the pivot, so a single product contraction exhibits the identity. -/

@[expose] public section
namespace TTOrder.Auxiliary

open Product.Placement Finset

variable {I K : Type} [Fintype I] [DecidableEq I] [Field K] {n : I → ℕ}
  {f : Labels n → Mat K}

omit [Fintype I] in
private theorem singleton_le (T : Tensor K n) (i : I) : cutRank T {i} ≤ n i := by
  let ev (x : Cells n {i}) := x ⟨i,mem_singleton_self _⟩
  have h : Function.Injective ev := by
    intro x y he
    funext ⟨j,hj⟩
    obtain rfl := mem_singleton.mp hj
    exact he
  exact (flatten T {i}).rank_le_card_height.trans
    ((Fintype.card_le_of_injective ev h).trans_eq (Fintype.card_fin _))

private theorem between_le (hf : f (fun _ => none) = 1) :
    3 ≤ partialRank (tensor f) start stop := by
  let x : Labels n := fun _ => none
  let z := Product.point K (pack x 0 0)
  have hd : Disjoint (start (I := I)) stop := by simp [start,stop]
  let M := contracted (tensor f) start stop hd z
  let r (u : Fin 3) : Cells (size n) start := fun i => pack x u 0 i
  let c (v : Fin 3) : Cells (size n) stop := fun i => pack x 0 v i
  have he : M.submatrix r c = 1 := by
    ext u v
    let a := pack x u v
    have hw : weight start (r u) (weight stop (c v) z) =
        weight start (fun i => a i) (weight stop (fun i => a i) (Product.point K a)) := by
      funext i j
      rcases i with _ | (_ | i) <;> simp [r,c,a,z,weight,start,stop,Product.point,pack] <;> rfl
    have hc := contracted_coordinate (tensor f) hd a
    change contracted (tensor f) start stop hd (Product.point K a)
      (fun i => a i) (fun i => a i) = tensor f a at hc
    change contracted (tensor f) start stop hd z (r u) (c v) = _
    rw [contracted,Matrix.of_apply,hw]
    refine hc.trans ?_
    simp [tensor,a,pack,x,hf]
  have h := M.rank_submatrix_le r c
  rw [he,Matrix.rank_one,Fintype.card_fin] at h
  exact h.trans (rank_le_partialRank _ hd z)

theorem endpoints (hf : f (fun _ => none) = 1) :
    cutRank (tensor f) start = 3 ∧ cutRank (tensor f) stop = 3 ∧
      partialRank (tensor f) start stop = 3 := by
  have hd : Disjoint (start (I := I)) stop := by simp [start,stop]
  have hs : cutRank (tensor f) start ≤ 3 := singleton_le _ none
  have he : cutRank (tensor f) stop ≤ 3 := singleton_le _ (some none)
  have h := between_le hf
  have hl := partialRank_sound (tensor f) (Subset.refl _) hd
  have hr := partialRank_sound (tensor f) (Subset.refl _) hd.symm
  rw [partialRank_swap] at hr
  exact ⟨le_antisymm hs (h.trans hl),le_antisymm he (h.trans hr),
    le_antisymm (hl.trans hs) h⟩

/-- The complement of the target can include axes outside B, since
their values never need to be changed by the search. -/
theorem partial_eq (hf : f (fun _ => none) = 1) (B : Finset I) :
    partialRank (tensor f) start (cut B)ᶜ = 3 := by
  have hd : Disjoint start (cut B)ᶜ := disjoint_compl_right.mono_left (start_subset B)
  have he : stop ⊆ (cut B)ᶜ := singleton_subset_iff.mpr (mem_compl.mpr (right_notMem B))
  exact le_antisymm ((partialRank_sound (tensor f) (Subset.refl _) hd).trans_eq (endpoints hf).1)
    ((endpoints hf).2.2.ge.trans (partialRank_mono _ hd (Subset.refl _) he))

end TTOrder.Auxiliary
