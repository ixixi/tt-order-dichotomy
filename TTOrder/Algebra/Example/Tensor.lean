module

public import TTOrder.Algebra.Example.Movement
public import TTOrder.Upper.Components.Factor

/-! Actual tensors for the example. The four polynomial axes are
binary. The end labels and the functional label have dimension three. -/

@[expose] public section
namespace TTOrder.SwitchExample

abbrev Axes (L : Type) := Fin 4 ⊕ L

def dims (L : Type) : Axes L → ℕ
  | .inl _ => 2
  | .inr _ => 3

variable {L : Type}

def bits (a : Coord (dims L)) : Word :=
  (decide ((a (.inl 0)).val = 1), decide ((a (.inl 1)).val = 1),
    decide ((a (.inl 2)).val = 1), decide ((a (.inl 3)).val = 1))

def put (s : Word) (f : L → Label) : Coord (dims L)
  | .inl i => if (![s.1,s.2.1,s.2.2.1,s.2.2.2] i) then (1 : Fin 2) else (0 : Fin 2)
  | .inr j => f j

@[simp] theorem bits_put (s : Word) (f : L → Label) : bits (put s f) = s := by
  rcases s with ⟨_ | _, _ | _, _ | _, _ | _⟩ <;> rfl

def index (l : L) (a : Coord (dims L)) : Index := (bits a,a (.inr l))

theorem index_surjective (l : L) : Function.Surjective (index l) := by
  rintro ⟨s,j⟩
  exact ⟨put s (fun _ => j), Prod.ext (bits_put s (fun _ : L => j)) rfl⟩

/-- On the side containing the functional, keep its index as well. -/
def pairIndex (l : Label) (a : Coord (dims Label)) : Index × Label :=
  (index l a,a (.inr 2))

theorem pair_surjective (l : Label) (hl : l ≠ 2) : Function.Surjective (pairIndex l) := by
  rintro ⟨⟨s,j⟩,f⟩
  refine ⟨put s (fun k => if k = 2 then f else j),?_⟩
  simp [pairIndex,index,hl,put]

variable [DecidableEq L]

def mask (S : Finset (Axes L)) : Word :=
  (decide (Sum.inl 0 ∈ S),decide (Sum.inl 1 ∈ S),
    decide (Sum.inl 2 ∈ S),decide (Sum.inl 3 ∈ S))

theorem bits_patch (S : Finset (Axes L)) (a b : Coord (dims L)) :
    bits (patch S a b) = mix (mask S) (bits a) (bits b) := by
  simp only [bits,patch,mix,mask,decide_eq_true_eq]
  split_ifs <;> rfl

variable (K : Type) [Field K]

noncomputable def fixed (d : Bool) : Tensor K (dims Bool) := fun a =>
  (if d then dual K else reg K) (coeff K (bits a)) (a (.inr false)) (a (.inr true))

noncomputable def switching : Tensor K (dims Label) := fun a =>
  mixed K (bits a) (a (.inr 0)) (a (.inr 1)) (a (.inr 2))

private theorem repeat_rank {X Y : Type} [Fintype L] [Fintype Y] (T : Tensor K (dims L))
    (S : Finset (Axes L)) (M : Matrix X Y K)
    {f : Coord (dims L) → X} {g : Coord (dims L) → Y}
    (hf : Function.Surjective f) (hg : Function.Surjective g)
    (he : fullCut T S = M.submatrix f g) : cutRank T S = M.rank := by
  obtain ⟨u,hu⟩ := hf.hasRightInverse
  obtain ⟨v,hv⟩ := hg.hasRightInverse
  rw [← fullCut_rank T S (put empty fun _ => 0), he]
  refine le_antisymm (Matrix.rank_submatrix_le ..) ?_
  have h := (M.submatrix f g).rank_submatrix_le u v
  rwa [Matrix.submatrix_submatrix, Function.RightInverse.id hu, Function.RightInverse.id hv,
    Matrix.submatrix_id_id] at h

theorem fixed_rank (d : Bool) (S : Finset (Axes Bool))
    (hl : Sum.inr false ∈ S) (hr : Sum.inr true ∉ S) :
    cutRank (fixed K d) S = (regular K (if d then flip (mask S) else mask S)).rank := by
  cases d with
  | false =>
    refine repeat_rank K _ _ _ (index_surjective false) (index_surjective true) ?_
    ext a b
    simp [fullCut,fixed,bits_patch,regular,index,patch,hl,hr]
  | true =>
    rw [ite_eq_left rfl, ← dual_rank]
    refine repeat_rank K _ _ _ (index_surjective false) (index_surjective true) ?_
    ext a b
    simp [fullCut,fixed,bits_patch,dualGrid,index,patch,hl,hr]

theorem switching_rank (S : Finset (Axes Label))
    (hl : Sum.inr 0 ∈ S) (hr : Sum.inr 1 ∉ S) :
    cutRank (switching K) S =
      (regular K (if Sum.inr 2 ∈ S then mask S else flip (mask S))).rank := by
  by_cases hf : Sum.inr 2 ∈ S
  · rw [ite_eq_left hf, ← late_rank]
    refine repeat_rank K _ _ _ (pair_surjective 0 (by decide)) (index_surjective 1) ?_
    ext a b
    simp [fullCut,switching,bits_patch,late,index,pairIndex,patch,hl,hr,hf]
  · rw [ite_eq_right hf, ← dual_rank, ← early_rank]
    refine repeat_rank K _ _ _ (index_surjective 0) (pair_surjective 1 (by decide)) ?_
    ext a b
    simp [fullCut,switching,bits_patch,early,index,pairIndex,patch,hl,hr,hf]

end TTOrder.SwitchExample
