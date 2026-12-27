module

public import TTOrder.Cost.FlatBuild.Basic

/-! Interpret the two labels adjacent to a core. The predecessor only
contributes coordinates on the previously read axes. -/

@[expose] public section
namespace TTOrder.FlatBuild

open Encoding Fixed Recover Labelled RawBasis
variable {d m p q b j : ℕ} {n : Fin d → ℕ} {K : Type} [Field K]
  {T : Tensor K n} {J : Finset (Fin d)} {L R : Mark} {eval : Value K}

def Accurate (T : Tensor K n) (eval : Value K) : Prop :=
  ∀ x : Coord n, eval ((List.finRange d).map fun i => (x i).val) = T x

def Finds (T : Tensor K n) (b : ℕ) (find : Finder) : Prop :=
  ∀ l : Path, (find l).1 = min (cutRank T (side d l)) b ∧
    ∃ u : Choices n (find l).1, (find l).2 = label (List.finRange d) u ∧
      (values T (side d l) u).det ≠ 0

def Loads (R : Mark) (F : Frame n) : Prop :=
  R.1 = F.r ∧ ∀ (a : Fin F.r) (i : Fin d), atPos R.2 a.val i.val = (F.paths a i).val

def Before (L : Mark) (A : Fin p → Cells n J) : Prop :=
  L.1 = p ∧ ∀ (a : Fin p) (i : Fin d) (hi : i ∈ J), atPos L.2 a.val i.val = (A a ⟨i,hi⟩).val

theorem forwards {F : Frame n} (h : Loads R F) (J : Finset (Fin d)) :
    Before R (F.rows J) := ⟨h.1,fun a i _ => h.2 a i⟩

theorem materialize {f : Finder} (hf : Finds T b f) (l : Path) :
    ∃ F : Frame n, Loads (f l) F ∧ F.r = min (cutRank T (side d l)) b ∧
      (F.matrix (side d l) T).det ≠ 0 := by
  obtain ⟨hr,u,hu,hd⟩ := hf l
  let F : Frame n := ⟨(f l).1,fun t i => u i t⟩
  refine ⟨F,⟨rfl,?_⟩,hr,?_⟩
  · intro a i
    change atPos (f l).2 a.val i.val = (u i a).val
    have ha : a.val < (f l).1 := a.isLt
    have hi : (List.finRange d)[i.val]'(by simp) = i := by simp
    simp [atPos,hu,label,List.getD_eq_getElem?_getD,Local.key,ha]
    exact congrArg (fun k => (u k a).val) hi
  · rw [values_minor] at hd
    exact hd

omit [Field K] in
theorem xval (ht : Accurate T eval) {F : Frame n} (hf : Loads R F) (l : Path)
    (t a : Fin F.r) : eval (cross d l R.2 t.val a.val) = F.matrix (side d l) T t a := by
  rw [cross,← Fixed.range_pos,List.map_map,Frame.matrix,Matrix.submatrix_apply,flatten,
    Matrix.of_apply,← ht]
  apply congrArg eval
  apply List.map_congr_left
  intro i _
  by_cases h : i.val ∈ l <;> simp [side,h,hf.2,Frame.rows,Frame.cols]

omit [Field K] in
theorem rightval (ht : Accurate T eval) {F : Frame n} (hf : Loads R F)
    (l : Path) {A : Fin p → Cells n (side d l)} (ha : Before L A)
    (i : Fin d) (x : Fin (n i)) (t : Fin p) (a : Fin F.r) :
    eval (joinAt d l i.val L.2 R.2 x.val t.val a.val) =
      rhs F (insert i (side d l)) T (addCell i (A t) x) a := by
  rw [joinAt,← Fixed.range_pos,List.map_map,rhs,flatten,Matrix.of_apply,← ht]
  apply congrArg eval
  apply List.map_congr_left
  intro k _
  by_cases h : k ∈ side d l
  · have hk : k.val ∈ l := (Finset.mem_filter.mp h).2
    simp [hk,h,ha.2 t k h,addCell]
  · have hk : k.val ∉ l := fun hh => h (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hh⟩)
    by_cases he : k = i
    · subst k; simp [hk,h,addCell]
    · simp [hk,h,he,Fin.val_inj,hf.2,Frame.cols]

omit [Field K] in
theorem make_eq (G : Encoding.Core K m p q) (f : ℕ → ℕ → ℕ → K)
    (hf : ∀ (x : Fin m) (t : Fin p) (k : Fin q), f x.val t.val k.val = G x t k) :
    make m p q f = Flat.block G := by
  unfold make Flat.block entries
  rw [List.ofFn_eq_map,← Fixed.range_pos,List.map_map]
  congr 1
  congr 1
  congr 1
  apply List.map_congr_left
  intro a _
  let u := finProdFinEquiv.symm a
  let v := finProdFinEquiv.symm u.1
  exact hf v.1 v.2 u.2

end TTOrder.FlatBuild
