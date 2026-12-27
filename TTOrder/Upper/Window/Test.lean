module

public import TTOrder.Upper.Window.Tensor

/-! Vary just one block of a possibly larger group held at its base.
The resulting matrix is a submatrix of the full restoration, and its
nonzero Schur residual supplies one rank above the context dimension. -/

@[expose] public section
namespace TTOrder.Window
open Product Module Frozen

variable {I K : Type} [DecidableEq I] [Fintype I] [Field K] {n : I → ℕ}
  {T : Tensor K n} {L R S Q B : Finset I} {F : Finset (Finset I)}
  {p : Pivot T (outer T L R S) Sᶜ (cutRank T S)}
  {A : Subalgebra K (Matrix (Fin (cutRank T S)) (Fin (cutRank T S)) K)}

noncomputable def value (hf : UniformFamily p.V (family T L R S) F A)
    (hb : B ∈ F) (Q : Finset I) (x y : Placement.Labels n) : A :=
  ⟨p.factor B (splice Q (Placement.rest p x) (Placement.rest p y)),
    hf.contains B hb (p.factor_mem _ _)⟩

theorem value_base (hf : UniformFamily p.V (family T L R S) F A)
    (hb : B ∈ F) (Q : Finset I) :
    value hf hb Q (fun _ => none) (fun _ => none) = 1 := by
  apply Subtype.ext
  change p.factor B (splice Q p.base p.base) = 1
  simp

private def label {Q : Finset I} (x : Cells n Q) : Placement.Labels n :=
  fun i => if hi : i ∈ Q then some (x ⟨i,hi⟩) else none

private theorem rest_label (p : Pivot T (outer T L R S) Sᶜ (cutRank T S))
    (x : Cells n Q) : Placement.rest p (label x) = weight Q x p.base := by
  funext i j
  by_cases h : i ∈ Q <;> simp [Placement.rest,label,weight,h]

theorem value_residual [Infinite K] (hw : Witness T L R S)
    (hf : UniformFamily p.V (family T L R S) F A) (hb : B ∈ F) (ho : B ∈ openBlocks F Q) :
    ∃ x y, value hf hb Q x y ≠
      value hf hb Q x (fun _ => none) * value hf hb Q (fun _ => none) y := by
  obtain ⟨_,hi,hn⟩ := mem_openBlocks.mp ho
  obtain ⟨x,y,he⟩ := p.residual_coordinates hw.bottom.2.2.le (cutRank_compl T S).le
    (hw.tight (hf.subset hb)) (hw.strict (hf.subset hb) hi hn)
  refine ⟨label x,label y,fun e => he (sub_eq_zero.mpr ?_)⟩
  have h := congrArg Subtype.val e
  simp only [value,Subalgebra.coe_mul,rest_label] at h
  exact h

def mask (B : Finset I) (x : Placement.Labels n) : Placement.Labels n :=
  fun i => if i ∈ B then x i else none

theorem value_eq (hf : UniformFamily p.V (family T L R S) F A) (hb : B ∈ F)
    (g : Group T (outer T L R S) Sᶜ (cutRank T S) F) (hB : B ⊆ g.axes)
    (x y : Placement.Labels n) :
    value hf hb Q x y = g.value hf
      (splice Q (Placement.rest p (mask B x)) (Placement.rest p (mask B y))) := by
  apply Subtype.ext
  unfold value Group.value Pivot.factor
  dsimp only
  congr 1
  funext i
  by_cases hi : i ∈ B
  · simp [splice,mask,Placement.rest,hi,hB hi]
  simp [splice,mask,Placement.rest,hi]

/-- The selected block B need not be the only block fixed to its base.
In particular one common set of specialized axes works for different B. -/
theorem test_bound [Infinite K] (ht : T ≠ 0) (hw : Witness T L R S)
    (hf : UniformFamily p.V (family T L R S) F A)
    (v : Placement T (outer T L R S) Sᶜ (cutRank T S) F Q)
    (hl : v.left.xs.length = spanningSize (finrank K A))
    (hr : v.right.xs.length = spanningSize (finrank K A))
    (hb : B ∈ F) (hB : B ⊆ v.opened.axes) (ho : B ∈ openBlocks F Q) :
    letI : CommRing A := hf.commRing
    let f := p.context A Q (v.background p)
    let r := (blocks fun x y => coordinates f (value hf hb Q x y)).rank
    finrank K (space f) + 1 ≤ r ∧ r ≤ cutRank T Q := by
  let : CommRing A := hf.commRing
  let f := p.context A Q (v.background p)
  obtain ⟨a,_⟩ := Function.ne_iff.mp ht
  have hs : Separates f := p.context_separates A Q (v.background_base p) a
  constructor
  · obtain ⟨x,y,he⟩ := value_residual hw hf hb ho
    have hn := residual_cost (coordinates f) (coordinates_faithful hs) (value hf hb Q)
      (fun _ => none) (fun _ => none) (fun _ : Unit => x) (fun _ : Unit => y)
      (value_base hf hb Q) (fun i j h => (h (Subsingleton.elim _ _)).elim) (fun _ => he)
    simpa only [Fintype.card_unit,Fintype.card_fin] using hn
  · let M := blocks fun x y : Placement.Labels n => coordinates f
      (v.opened.value hf (splice Q (Placement.rest p x) (Placement.rest p y)))
    let ix (x : Placement.Labels n × Fin (finrank K (space f))) := (mask B x.1,x.2)
    have e : (blocks fun x y => coordinates f (value hf hb Q x y)) = M.submatrix ix ix := by
      ext ⟨x,i⟩ ⟨y,j⟩
      change coordinates f (value hf hb Q x y) i j = _
      rw [value_eq hf hb v.opened hB]
      rfl
    exact (congrArg Matrix.rank e).trans_le ((M.rank_submatrix_le ix ix).trans_eq
      (v.open_rank hf hw.bottom.2.2.le (cutRank_compl T S).le a hl hr).symm)

end TTOrder.Window
