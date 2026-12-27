module

public import TTOrder.Upper.Crossing.Bound

/-! Embed two crossing cuts into a four-index array. Each difference
of cuts is given one extra index for the chosen product evaluation. -/

@[expose] public section
namespace TTOrder.Crossing

variable {I K : Type} [Fintype I] [DecidableEq I] [Field K] {n : I → ℕ}
  {X Y L R U V : Finset I}

def select (q : Option (Cells n U)) (z : Covectors K n) : Covectors K n :=
  match q with
  | none => z
  | some x => weight U x z

omit [Fintype I] in
theorem select_out (q : Option (Cells n U)) (z : Covectors K n) {i : I} (hi : i ∉ U) :
    select q z i = z i := by
  cases q <;> funext v <;> simp [select, weight, hi]

def bundle (T : Tensor K n) (hd : Disjoint L R) (U V : Finset I) (z : Covectors K n) :
    Quad K (Option (Cells n U)) (Cells n L) (Option (Cells n V)) (Cells n R) :=
  fun x b y => contracted T L R hd (select x (select y z)) b

theorem bundle_front (T : Tensor K n) (hd : Disjoint L R) (z : Covectors K n)
    (hl : L ⊆ X) (hr : Disjoint X R) (hu : U ⊆ X) (hv : Disjoint X V) :
    (front (bundle T hd U V z)).rank ≤ cutRank T X := by
  let P : Matrix (Option (Cells n U) × Cells n L) (Cells n X) K :=
    Matrix.of fun x => leftWeights X L (select x.1 z) x.2
  let Q : Matrix (OtherCells n X) (Option (Cells n V) × Cells n R) K :=
    Matrix.of fun d y => rightWeights X R (select y.1 z) d y.2
  have he : front (bundle T hd U V z) = P * (flatten T X * Q) := by
    ext ⟨x,b⟩ ⟨y,d⟩
    change contracted T L R hd (select x (select y z)) b d = _
    rw [contracted_eq_mul T hd _ hl hr, Matrix.mul_apply, Matrix.mul_apply]
    apply Finset.sum_congr rfl
    intro u _
    congr 1
    · apply Finset.prod_congr rfl
      intro i _
      have hi := Finset.disjoint_left.mp hv i.property
      have hsel : select x (select y z) i = select x z i := by
        cases x <;> cases y <;> funext v <;> simp [select,weight,hi]
      simp [weight,hsel]
    · rw [Matrix.mul_apply, Matrix.mul_apply]
      apply Finset.sum_congr rfl
      intro v _
      congr 1
      apply Finset.prod_congr rfl
      intro i _
      have hi : i.val ∉ U := fun h => i.property (hu h)
      simp [weight,select_out x (select y z) hi]
  rw [he]
  exact (Matrix.rank_mul_le_right ..).trans (Matrix.rank_mul_le_left ..)

theorem turn_bundle (T : Tensor K n) (hd : Disjoint L R) (z : Covectors K n)
    (huv : Disjoint U V) :
    turn (bundle T hd U V z) = bundle T hd V U z := by
  funext y b x d
  change contracted T L R hd (select x (select y z)) b d =
    contracted T L R hd (select y (select x z)) b d
  suffices select x (select y z) = select y (select x z) by rw [this]
  cases x with
  | none => rfl
  | some x =>
    cases y with
    | none => rfl
    | some y =>
      funext i v
      by_cases hi : i ∈ U
      · simp [select,weight,hi,Finset.disjoint_left.mp huv hi]
      · simp [select,weight,hi]

theorem separate (X Y : Finset I) : Disjoint (X ∩ Y) (X ∪ Y)ᶜ :=
  disjoint_compl_right.mono_left (Finset.inter_subset_left.trans Finset.subset_union_left)

abbrev crossingArray (T : Tensor K n) (X Y : Finset I) (z : Covectors K n) :=
  bundle T (separate X Y) (X \ Y) (Y \ X) z

theorem coordinate (T : Tensor K n) (X Y : Finset I) (z : Covectors K n) (p : Coord n) :
    crossingArray T X Y z (some (fun i => p i)) (fun i => p i)
      (some (fun i => p i)) (fun i => p i) = T p := by
  rw [← contracted_coordinate T (separate X Y) p]
  unfold crossingArray bundle
  simp only [contracted,Matrix.of_apply]
  apply Finset.sum_congr rfl
  intro u _
  congr 1
  apply Finset.prod_congr rfl
  intro i _
  by_cases hx : i ∈ X <;> by_cases hy : i ∈ Y <;> simp [select, weight, hx, hy]

theorem outside_cut (T : Tensor K n) (X Y : Finset I) (z : Covectors K n) :
    cutRank T (X ∪ Y) ≤ (outside (crossingArray T X Y z)).rank := by
  let f (p : Cells n (X ∪ Y)) :=
    (some (fun i : {i // i ∈ X \ Y} => p ⟨i,Finset.mem_union_left _ (Finset.mem_sdiff.mp i.property).1⟩),
     (fun i : {i // i ∈ X ∩ Y} => p ⟨i,Finset.mem_union_left _ (Finset.mem_inter.mp i.property).1⟩),
     some (fun i : {i // i ∈ Y \ X} => p ⟨i,Finset.mem_union_right _ (Finset.mem_sdiff.mp i.property).1⟩))
  let g (q : OtherCells n (X ∪ Y)) : Cells n (X ∪ Y)ᶜ := fun i => q ⟨i,Finset.mem_compl.mp i.property⟩
  have he : flatten T (X ∪ Y) = (outside (crossingArray T X Y z)).submatrix f g := by
    ext p q
    change T (joinCells n (X ∪ Y) (p,q)) = _
    rw [← coordinate T X Y z (joinCells n (X ∪ Y) (p,q))]
    simp only [Matrix.submatrix_apply, outside, Matrix.of_apply, f, g]
    congr 1
    · congr 1
      funext i
      exact dite_eq_left (Finset.mem_union_left _ (Finset.mem_sdiff.mp i.property).1)
    · funext i
      exact dite_eq_left (Finset.mem_union_left _ (Finset.mem_inter.mp i.property).1)
    · congr 1
      funext i
      exact dite_eq_left (Finset.mem_union_right _ (Finset.mem_sdiff.mp i.property).1)
    · funext i
      exact dite_eq_right (Finset.mem_compl.mp i.property)
  unfold cutRank
  rw [he]
  exact Matrix.rank_submatrix_le ..

theorem inside_cut (T : Tensor K n) (X Y : Finset I) (z : Covectors K n) :
    cutRank T (X ∩ Y) ≤ (inside (crossingArray T X Y z)).rank := by
  let g (q : OtherCells n (X ∩ Y)) :=
    (some (fun i : {i // i ∈ X \ Y} => q ⟨i,fun h => (Finset.mem_sdiff.mp i.property).2
        (Finset.mem_inter.mp h).2⟩),
     some (fun i : {i // i ∈ Y \ X} => q ⟨i,fun h => (Finset.mem_sdiff.mp i.property).2
        (Finset.mem_inter.mp h).1⟩),
     (fun i : {i // i ∈ (X ∪ Y)ᶜ} => q ⟨i,Finset.disjoint_right.mp (separate X Y) i.property⟩))
  have he : flatten T (X ∩ Y) = (inside (crossingArray T X Y z)).submatrix id g := by
    ext p q
    change T (joinCells n (X ∩ Y) (p,q)) = _
    rw [← coordinate T X Y z (joinCells n (X ∩ Y) (p,q))]
    simp only [Matrix.submatrix_apply, inside, Matrix.of_apply, id, g]
    congr 1
    · congr 1
      funext i
      exact dite_eq_right (fun h => (Finset.mem_sdiff.mp i.property).2 (Finset.mem_inter.mp h).2)
    · funext i
      exact dite_eq_left i.property
    · congr 1
      funext i
      exact dite_eq_right (fun h => (Finset.mem_sdiff.mp i.property).2 (Finset.mem_inter.mp h).1)
    · funext i
      exact dite_eq_right (Finset.disjoint_right.mp (separate X Y) i.property)
  unfold cutRank
  rw [he]
  exact Matrix.rank_submatrix_le ..

end TTOrder.Crossing
