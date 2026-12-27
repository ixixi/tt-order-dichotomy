module

public import TTOrder.Cost.FlatBuild.Lookup

/-! A dense cross table gives the transpose needed in Cramer's rule. -/

@[expose] public section
namespace TTOrder.FlatBuild

open Encoding Fixed Recover Labelled RawBasis
variable {d p b : ℕ} {n : Fin d → ℕ} {K : Type} [Field K]
  {T : Tensor K n} {L R : Mark} {eval : Value K}

theorem side_cons (l : Path) (i : Fin d) :
    side d (i.val :: l) = insert i (side d l) := by
  ext a
  simp [side,Fin.val_inj]

theorem sample (ht : Accurate T eval) {F : Frame n} (hf : Loads R F) (l : Path)
    (a t : Fin F.r) :
    ((table eval d l R).getD a.val []).getD t.val 0 =
      F.matrix (side d l) T t a := by
  rw [← xval ht hf]
  simp [table,hf.1,List.getD_eq_getElem?_getD]

theorem component_layer (ht : Accurate T eval) {F : Frame n} (hf : Loads R F)
    (hr : F.r ≤ b) (l : Path) {A : Fin p → Cells n (side d l)} (ha : Before L A)
    (i : Fin d) (x : Fin (n i)) (t : Fin p) (k : Fin F.r) :
    component eval b d l i.val L R false x.val t.val k.val =
      coords F (insert i (side d l)) T (addCell i (A t) x) k := by
  let M := table eval d (i.val::l) R
  let f (a : ℕ) := eval (joinAt d l i.val L.2 R.2 x.val t.val a)
  have hm : (Matrix.of fun a s : Fin F.r => (M.getD a.val []).getD s.val 0) =
      (F.matrix (insert i (side d l)) T).transpose := by
    ext a s
    exact (sample ht hf _ a s).trans (by rw [side_cons]; rfl)
  have hrhs : (fun a : Fin F.r => ((List.range R.1).map f).getD a.val 0) =
      rhs F (insert i (side d l)) T (addCell i (A t) x) := by
    funext a
    rw [← rightval ht hf l ha]
    simp [hf.1,List.getD_eq_getElem?_getD,f]
  change FlatSolve.solve b R.1 M ((List.range R.1).map f) k.val = _
  conv => lhs; arg 2; rw [hf.1]
  rw [FlatSolve.solve_eq hr,hm,hrhs,coords]

theorem component_last (ht : Accurate T eval) (b : ℕ) (l : Path)
    {A : Fin p → Cells n (side d l)} (ha : Before L A)
    (i : Fin d) (x : Fin (n i)) (t : Fin p) (k : Fin 1)
    (z : Coord n) (hz : ∀ i, (z i).val = 0) :
    component eval b d l i.val L (1,[]) true x.val t.val k.val =
      T (fill (insert i (side d l)) (addCell i (A t) x) z) := by
  let F : Frame n := ⟨1,fun _ => z⟩
  have hf : Loads (1,[]) F := ⟨rfl,by intro a j; simp [F,atPos,hz]⟩
  exact rightval ht hf l ha i x t (0 : Fin 1)

end TTOrder.FlatBuild
