module

public import TTOrder.Algebra.Example.Polynomial
public import TTOrder.Minors

/-! Rank certificates for the regular action. Selected rows contain an
identity minor and every other row is either zero or one of those rows. -/

@[expose] public section
namespace TTOrder.SwitchExample

open Matrix

abbrev Index := Word × Label

def mix (s a b : Word) : Word :=
  (if s.1 then a.1 else b.1, if s.2.1 then a.2.1 else b.2.1,
    if s.2.2.1 then a.2.2.1 else b.2.2.1, if s.2.2.2 then a.2.2.2 else b.2.2.2)

def empty : Word := (false,false,false,false)
def x : Word := (true,false,false,false)
def y : Word := (false,true,false,false)
def w : Word := (false,false,true,false)
def t : Word := (false,false,false,true)

def flip (s : Word) : Word := (!s.1,!s.2.1,!s.2.2.1,!s.2.2.2)

def xy : Word := (true,true,false,false)

def support (s : Word) (i j : Index) : Bool :=
  decide (mult (letter (mix s i.1 j.1)) j.2 = some i.2)

variable (K : Type) [Field K]

/-- Each side may repeat coordinates outside its own group. -/
noncomputable def regular (s : Word) := Matrix.of fun i j : Index =>
  reg K (coeff K (mix s i.1 j.1)) i.2 j.2

theorem regular_apply (s : Word) (i j : Index) :
    regular K s i j = if support s i j then 1 else 0 := by
  simp only [regular,of_apply,entry,support,decide_eq_true_eq]

private theorem certify {k : ℕ} {s : Word} (l r : Fin k → Index)
    (minor : ∀ i j, support s (l i) (r j) = decide (i = j))
    (cover : ∀ i, (∀ j, support s i j = false) ∨ ∃ a, ∀ j, support s i j = support s (l a) j) :
    (regular K s).rank = k := by
  let M := regular K s
  let N := M.submatrix l id
  have h : M.submatrix l r = 1 := by
    ext i j
    simp only [M,submatrix_apply,regular_apply,minor,decide_eq_true_eq,Matrix.one_apply]
  have he : Submodule.span K (Set.range M.row) ≤ Submodule.span K (Set.range N.row) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    rcases cover i with hz | ⟨a,ha⟩
    · have h₀ : M.row i = 0 := by funext j; simp [M, Matrix.row,regular_apply,hz]
      rw [h₀]
      exact Submodule.zero_mem _
    · apply Submodule.subset_span
      refine ⟨a,?_⟩
      funext j
      simp only [N,M,Matrix.row,submatrix_apply,id_eq,regular_apply,ha]
  have hu := Submodule.finrank_mono he
  rw [finrank_span_range_row,finrank_span_range_row] at hu
  have hd := M.rank_submatrix_le l r
  rw [h,Matrix.rank_one,Fintype.card_fin] at hd
  exact le_antisymm (hu.trans ((rank_le_card_height _).trans_eq (Fintype.card_fin _))) hd

private def three (i : Fin 3) : Index := (empty,i)
private def four (a : Index) (i : Fin 4) : Index :=
  if hi : i.val < 3 then (empty,⟨i.val,hi⟩) else a
private def five (a b : Index) (i : Fin 5) : Index :=
  if hi : i.val < 3 then (empty,⟨i.val,hi⟩) else if i.val = 3 then a else b

theorem rank_x : (regular K x).rank = 5 :=
  certify K (five (x,1) (x,2)) (five (y,0) (w,0)) (by decide) (by decide)

theorem rank_y : (regular K y).rank = 5 :=
  certify K (five (y,1) (y,2)) (five (x,0) (w,0)) (by decide) (by decide)

theorem rank_w : (regular K w).rank = 5 :=
  certify K (five (w,1) (w,2)) (five (t,0) (x,0)) (by decide) (by decide)

theorem rank_t : (regular K t).rank = 5 :=
  certify K (five (t,1) (t,2)) (five (w,0) (x,0)) (by decide) (by decide)

theorem rank_xy : (regular K xy).rank = 4 :=
  certify K (four (x,2)) (four (w,0)) (by decide) (by decide)

theorem rank_wt : (regular K (flip xy)).rank = 4 :=
  certify K (four (w,2)) (four (x,0)) (by decide) (by decide)

theorem rank_xyw : (regular K (flip t)).rank = 4 :=
  certify K (four (w,1)) (four (t,0)) (by decide) (by decide)

theorem rank_ywt : (regular K (flip x)).rank = 4 :=
  certify K (four (y,1)) (four (x,0)) (by decide) (by decide)

theorem rank_empty : (regular K empty).rank = 3 :=
  certify K three three (by decide) (by decide)

theorem rank_all : (regular K (flip empty)).rank = 3 :=
  certify K three three (by decide) (by decide)

end TTOrder.SwitchExample
