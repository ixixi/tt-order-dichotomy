module

public import TTOrder.Cost.SweepWork

/-! Read the coordinate labels of a nonzero minor on a complete cut.
All physical assignments for the chosen rows and columns are fixed
once per cut. Every extension of a preceding row uses the same columns. -/

@[expose] public section
namespace TTOrder.Recover
open Finset Oracle

variable {I K : Type} {n : I → ℕ} [DecidableEq I] {w : List I} {j p : ℕ}

/-- Evaluate f once per list entry and store the resulting dependent
table as updates. Coordinates outside the list retain the default. -/
def store {Y : I → Type} (l : List I) (z f : ∀ i, Y i) : ∀ i, Y i :=
  l.foldr (fun i y => Function.update y i (f i)) z

theorem store_mem {Y : I → Type} (l : List I) (z f : ∀ i, Y i)
    (i : I) (hi : i ∈ l) : store l z f i = f i := by
  induction l with
  | nil => contradiction
  | cons a l ih =>
    by_cases h : i = a
    · subst i
      exact Function.update_self _ _ _
    exact (Function.update_of_ne h _ _).trans (ih (List.mem_cons.mp hi |>.resolve_left h))

structure Frame (n : I → ℕ) where
  r : ℕ
  paths : Fin r → Coord n

def Frame.rows (F : Frame n) (J : Finset I) (a : Fin F.r) : Cells n J :=
  fun i => F.paths a i

def Frame.cols (F : Frame n) (J : Finset I) (a : Fin F.r) : OtherCells n J :=
  fun i => F.paths a i

def Frame.matrix (F : Frame n) (J : Finset I) (T : Tensor K n) :
    Matrix (Fin F.r) (Fin F.r) K :=
  (flatten T J).submatrix (F.rows J) (F.cols J)

variable [Field K] [DecidableEq K]

def read (z : Fin p) (v : Fin p → K) : Fin p :=
  ((List.finRange p).find? (fun i => decide (v i ≠ 0))).getD z

theorem read_delta (z x : Fin p) :
    read z (fun i => if i = x then (1 : K) else 0) = x := by
  unfold read
  cases h : (List.finRange p).find? (fun i => decide ((if i = x then (1 : K) else 0) ≠ 0)) with
  | none => exact (List.find?_eq_none.mp h x (List.mem_finRange x) (by simp)).elim
  | some y =>
    have ht := List.find?_some h
    simpa using ht

def materialize (z : Coord n) (w : List I) (u : Plan K n j) : Frame n :=
  ⟨j,store (List.finRange j) (fun _ => z)
    (fun a => store w z (fun i => read (z i) (u i a a)))⟩

variable [Fintype I] (J : Finset I)

theorem rows_of_table (z : Coord n) (hw : w.toFinset = univ)
    (a : Fin j → Cells n J) (b : Fin j → Cells n Jᶜ) (u : Covectors K n) :
    (materialize z w (table a b u)).rows J = a := by
  funext t i
  change Fin j at t
  have him : i.val ∈ w := List.mem_toFinset.mp (by rw [hw]; exact mem_univ _)
  unfold Frame.rows materialize
  dsimp only
  rw [store_mem _ _ _ t (List.mem_finRange t),store_mem _ _ _ i.val him]
  have he : table a b u i.val t t = fun v => if v = a t i then 1 else 0 := by
    funext v
    simp [table,weight,i.property]
  rw [he,read_delta]

theorem cols_of_table (z : Coord n) (hw : w.toFinset = univ)
    (a : Fin j → Cells n J) (b : Fin j → Cells n Jᶜ) (u : Covectors K n) :
    (materialize z w (table a b u)).cols J =
      fun (t : Fin j) (i : {i // i ∉ J}) => b t ⟨i.val,mem_compl.mpr i.property⟩ := by
  funext t i
  change Fin j at t
  have him : i.val ∈ w := List.mem_toFinset.mp (by rw [hw]; exact mem_univ _)
  unfold Frame.cols materialize
  dsimp only
  rw [store_mem _ _ _ t (List.mem_finRange t),store_mem _ _ _ i.val him]
  have he : table a b u i.val t t =
      fun v => if v = b t ⟨i.val,mem_compl.mpr i.property⟩ then 1 else 0 := by
    funext v
    simp [table,weight,i.property]
  rw [he,read_delta]

omit [DecidableEq K] in
theorem matrix_compl (T : Tensor K n) (a : Fin j → Cells n J)
    (b : Fin j → Cells n Jᶜ) (z : Covectors K n) :
    (flatten T J).submatrix a (fun (t : Fin j) (i : {i // i ∉ J}) => b t ⟨i.val,mem_compl.mpr i.property⟩) =
    (contracted T J Jᶜ disjoint_compl_right z).submatrix a b := by
  rw [contracted_eq_mul T _ z (Finset.Subset.refl J) disjoint_compl_right,
    leftWeights_self,Matrix.one_mul]
  ext s t
  let y : OtherCells n J := fun i => b t ⟨i.val,mem_compl.mpr i.property⟩
  rw [Matrix.submatrix_apply,Matrix.submatrix_apply,Matrix.mul_apply,Finset.sum_eq_single y]
  · suffices rightWeights J Jᶜ z y (b t) = 1 by rw [this,mul_one]
    apply Finset.prod_eq_one
    intro i _
    simp [weight,y,mem_compl.mpr i.property]
  · intro x _ hx
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hx
    apply mul_eq_zero_of_right
    apply Finset.prod_eq_zero (mem_univ i)
    simp only [weight,dite_eq_left (mem_compl.mpr i.property)]
    exact ite_eq_right hi
  · simp

theorem selected (z : Coord n) (C : Train K n w 1) (hn : w.Nodup) (hw : w.toFinset = univ)
    {x : Row K n j 1} (hx : (SweepWork.test J Jᶜ [] j C).1 = some x) :
    ((materialize z w x.2).matrix J C.eval).det ≠ 0 := by
  obtain ⟨P,_,ht,_⟩ := SweepWork.extract J Jᶜ [] C hn hw disjoint_compl_right hx
  rw [ht,Frame.matrix,rows_of_table J z hw,cols_of_table J z hw]
  exact (congrArg Matrix.det (matrix_compl J C.eval P.a P.b P.base)).trans_ne P.det

end TTOrder.Recover
