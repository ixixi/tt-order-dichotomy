module

public import TTOrder.Upper.Window.Context

/-! If all other blocks of a specialized group are whole, their
matrix factors act on complete block rows or columns. Base labels
supply the reverse rank inequality. -/

@[expose] public section
namespace TTOrder.Window

open Product Module Frozen

variable {I K : Type} [Field K]

private theorem blocks_mul_le {X Y m : Type} [Fintype X] [Fintype Y] [Fintype m]
    (L : X → Matrix m m K) (M : X → Y → Matrix m m K) (R : Y → Matrix m m K) :
    (blocks fun i j => L i * M i j * R j).rank ≤ (blocks M).rank := by
  classical
  let P := Matrix.of fun i j : X × m => if i.1 = j.1 then L i.1 i.2 j.2 else 0
  let Q := Matrix.of fun i j : Y × m => if i.1 = j.1 then R j.1 i.2 j.2 else 0
  have hl : P * blocks M = blocks fun i j => L i * M i j := by
    ext ⟨i,a⟩ ⟨j,b⟩
    simp [P,Frozen.blocks,Matrix.mul_apply,Fintype.sum_prod_type,ite_mul]
  have hr : (blocks fun i j => L i * M i j * R j) = P * blocks M * Q := by
    rw [hl]
    ext ⟨i,a⟩ ⟨j,b⟩
    simp [Q,Frozen.blocks,Matrix.mul_apply,Fintype.sum_prod_type,mul_ite]
  rw [hr]
  exact (Matrix.rank_mul_le_left ..).trans (Matrix.rank_mul_le_right ..)

variable [DecidableEq I] [Fintype I] {n : I → ℕ}
  {T : Tensor K n} {L R S Q B E : Finset I} {F : Finset (Finset I)}
  {p : Pivot T (outer T L R S) Sᶜ (cutRank T S)}
  {A : Subalgebra K (Matrix (Fin (cutRank T S)) (Fin (cutRank T S)) K)}
  (hf : UniformFamily p.V (family T L R S) F A)
  (g : Group T (outer T L R S) Sᶜ (cutRank T S) F)

private noncomputable def memberValue (z : Covectors K n) (E : Finset I) : A :=
  if h : E ∈ F then ⟨p.factor E z,hf.contains E h (p.factor_mem _ _)⟩ else 1

private theorem group_product (z : Covectors K n) :
    g.value hf z = (g.xs.map (memberValue hf z)).prod := by
  apply Subtype.ext
  change p.factor g.axes z = A.val _
  rw [map_list_prod,List.map_map,Group.axes,p.product _ g.tight g.pairwise]
  congr 1
  apply List.map_congr_left
  intro E he
  simp [memberValue,g.inside E he]

private theorem at_base (z : Covectors K n) (he : E ∈ F) (hz : ∀ i ∈ E, z i = p.base i) :
    memberValue hf z E = 1 := by
  apply Subtype.ext
  simpa only [memberValue,dite_eq_left he,Subalgebra.coe_one] using
    (p.congr_factor hz).trans (p.factor_base E)

private theorem on_group (z z' : Covectors K n) (he : E ∈ F) (hz : ∀ i ∈ E, z i = z' i) :
    memberValue hf z E = memberValue hf z' E := by
  apply Subtype.ext
  simpa only [memberValue,dite_eq_left he] using p.congr_factor hz

/-- All whole factors are grouped on their respective sides of B in
the selected algebra. No commutativity of outside blocks is needed. -/
theorem split_whole (hb : B ∈ F) (hB : B ⊆ g.axes)
    (whole : ∀ E ∈ g.xs, E ≠ B → E ⊆ Q ∨ Disjoint E Q)
    (x y : Placement.Labels n) :
    g.value hf (splice Q (Placement.rest p x) (Placement.rest p y)) =
      g.value hf (splice (Q \ B) (Placement.rest p x) p.base) * value hf hb Q x y *
        g.value hf (splice (Qᶜ \ B) (Placement.rest p y) p.base) := by
  let : CommRing A := hf.commRing
  rw [value_eq hf hb g hB]
  simp only [group_product,← List.prod_map_mul]
  congr 1
  apply List.map_congr_left
  intro E he
  have hm := g.inside E he
  by_cases h : E = B
  · subst E
    rw [at_base hf (splice (Q \ B) (Placement.rest p x) p.base) hb
          (fun i hi => by simp [splice,hi]),
        at_base hf (splice (Qᶜ \ B) (Placement.rest p y) p.base) hb
          (fun i hi => by simp [splice,hi]),one_mul,mul_one]
    exact on_group hf _ _ hb (fun i hi => by simp [splice,mask,Placement.rest,hi])
  have dh := Finset.disjoint_left.mp (blocks_disjoint (hf.subset hm) (hf.subset hb) h)
  rw [at_base hf (splice Q (Placement.rest p (mask B x)) (Placement.rest p (mask B y))) hm
    (fun i hi => by simp [splice,mask,Placement.rest,dh hi]),mul_one]
  rcases whole E he h with hl | hr
  · rw [at_base hf (splice (Qᶜ \ B) (Placement.rest p y) p.base) hm
      (fun i hi => by simp [splice,hl hi]),mul_one]
    exact on_group hf _ _ hm (fun i hi => by simp [splice,hl hi,dh hi])
  have hn := Finset.disjoint_left.mp hr
  rw [at_base hf (splice (Q \ B) (Placement.rest p x) p.base) hm
    (fun i hi => by simp [splice,hn hi]),one_mul]
  exact on_group hf _ _ hm (fun i hi => by simp [splice,hn hi,dh hi])

/-- Test a single block, including either endpoint, while all other
members of the specialized group lie wholly on one side. -/
theorem rank_whole {m : Type} [Fintype m] [DecidableEq m]
    (ρ : A →ₐ[K] Matrix m m K) (hb : B ∈ F) (hB : B ⊆ g.axes)
    (whole : ∀ E ∈ g.xs, E ≠ B → E ⊆ Q ∨ Disjoint E Q) :
    (blocks fun x y : Placement.Labels n =>
      ρ (g.value hf (splice Q (Placement.rest p x) (Placement.rest p y)))).rank =
    (blocks fun x y => ρ (value hf hb Q x y)).rank := by
  apply le_antisymm
  · simp only [split_whole hf g hb hB whole,map_mul]
    exact blocks_mul_le _ _ _
  · let M := blocks fun x y : Placement.Labels n =>
      ρ (g.value hf (splice Q (Placement.rest p x) (Placement.rest p y)))
    let ix (x : Placement.Labels n × m) := (mask B x.1,x.2)
    have he : (blocks fun x y => ρ (value hf hb Q x y)) = M.submatrix ix ix := by
      ext ⟨x,i⟩ ⟨y,j⟩
      change ρ (value hf hb Q x y) i j = _
      rw [value_eq hf hb g hB]
      rfl
    exact (congrArg Matrix.rank he).trans_le (M.rank_submatrix_le ix ix)

end TTOrder.Window
