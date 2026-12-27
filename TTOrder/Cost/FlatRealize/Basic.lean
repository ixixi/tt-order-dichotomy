module

public import TTOrder.Cost.FlatAlgebra
public import TTOrder.Cost.FlatAux.Code

/-! A nonzero coordinate minor of the matrix list gives a left
inverse on the algebra. The same coordinates are used over every
extension field. -/

@[expose] public section
namespace TTOrder.FlatRealize

open Module
open Prepare (Mat space)

variable {K F : Type} [Field K] [Field F] {j r : ℕ}

abbrev Chart (j r : ℕ) := Fin r → Fin j × Fin j

def basisAt (xs : List (Mat K j)) (i : Fin r) : Mat K j := xs.getD i.val 0

def sample (p : Chart j r) : Mat K j →ₗ[K] (Fin r → K) where
  toFun X i := X (p i).1 (p i).2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def table (p : Chart j r) (b : Fin r → Mat K j) : Mat K r :=
  Matrix.of fun i k => sample p (b k) i

noncomputable def read (p : Chart j r) (b : Fin r → Mat K j) : Mat K j →ₗ[K] (Fin r → K) :=
  (table p b)⁻¹.mulVecLin.comp (sample p)

theorem read_apply (p : Chart j r) (b : Fin r → Mat K j) (X : Mat K j) (i : Fin r) :
    read p b X i = ∑ k, (table p b)⁻¹ i k * sample p X k := rfl

theorem exists_chart (b : Fin r → Mat K j) (hb : LinearIndependent K b) :
    ∃ p : Chart j r, (table p b).det ≠ 0 := by
  let T : Matrix (Fin j × Fin j) (Fin r) K :=
    Matrix.of fun i k => b k i.1 i.2
  have ht : LinearIndependent K T.transpose.row :=
    hb.map' Prepare.flattenMap (LinearMap.ker_eq_bot.mpr Prepare.flatten_injective)
  have hr : T.rank = r := by
    rw [← Matrix.rank_transpose,ht.rank_matrix,Fintype.card_fin]
  obtain ⟨f,_,_,hf⟩ := row_basis T
  let e := finCongr hr.symm
  refine ⟨f ∘ e,?_⟩
  have hi : LinearIndependent K (table (f ∘ e) b).row := hf.comp e e.injective
  exact ((Matrix.isUnit_iff_isUnit_det _).mp (Matrix.linearIndependent_row_iff_isUnit.mp hi)).ne_zero

variable {A : Subalgebra F (Mat F j)} (φ : K →+* F)

theorem basis_of_list [Nonempty (Fin r)] {xs : List (Mat K j)}
    (hs : space (xs.map φ.mapMatrix) = A.toSubmodule)
    (hi : LinearIndependent F (xs.map φ.mapMatrix).get) (hr : finrank F A = r) :
    ∃ b : Basis (Fin r) F A, ∀ i, (b i).val = φ.mapMatrix (basisAt xs i) := by
  let y := xs.map φ.mapMatrix
  have he : y.length = r := by
    have hh := linearIndependent_iff_card_eq_finrank_span.mp hi
    rw [Fintype.card_fin,← FlatAlgebra.dimension_get,FlatAlgebra.dimension_eq,hs,
      Subalgebra.finrank_toSubmodule] at hh
    exact hh.trans hr
  let e := finCongr he.symm
  have hy (i : Fin r) : y.get (e i) ∈ A := by
    change _ ∈ A.toSubmodule
    rw [← hs]
    exact Submodule.subset_span (List.get_mem y (e i))
  let f : Fin r → A := fun i => ⟨_,hy i⟩
  have hf : LinearIndependent F f := LinearIndependent.of_comp A.val.toLinearMap
    (hi.comp e e.injective)
  have hc : Fintype.card (Fin r) = finrank F A := (Fintype.card_fin _).trans hr.symm
  refine ⟨basisOfLinearIndependentOfCardEqFinrank hf hc,?_⟩
  intro i
  rw [coe_basisOfLinearIndependentOfCardEqFinrank]
  have hil : i.val < xs.length := by
    have hlen : xs.length = r := by simpa [y] using he
    rw [hlen]; exact i.isLt
  change (xs.map φ.mapMatrix)[(e i).val] = _
  rw [List.getElem_map,basisAt,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hil]
  rfl

theorem table_map (p : Chart j r) (b : Fin r → Mat K j) :
    table p (φ.mapMatrix ∘ b) = φ.mapMatrix (table p b) := rfl

theorem inverse_map (M : Mat K j) (hm : M.det ≠ 0) :
    (φ.mapMatrix M)⁻¹ = φ.mapMatrix M⁻¹ := by
  apply Matrix.inv_eq_left_inv
  rw [← map_mul,Matrix.nonsing_inv_mul M (isUnit_iff_ne_zero.mpr hm),map_one]

theorem read_map (p : Chart j r) (b : Fin r → Mat K j) (hp : (table p b).det ≠ 0)
    (X : Mat K j) (i : Fin r) :
    φ (read p b X i) = read p (φ.mapMatrix ∘ b) (φ.mapMatrix X) i := by
  rw [read_apply,read_apply,table_map,inverse_map φ _ hp,map_sum]
  exact Finset.sum_congr rfl fun _ _ => map_mul φ _ _

theorem read_basis (p : Chart j r) (b : Basis (Fin r) F A)
    {w : Fin r → Mat F j} (hw : ∀ i, (b i).val = w i) (hp : (table p w).det ≠ 0)
    (a : A) (i : Fin r) : read p w a.val i = b.repr a i := by
  let v : Fin r → F := fun i => b.repr a i
  have he : (table p w).mulVec v = sample p a.val := by
    have hs := congrArg (fun a => sample p (A.val a)) (b.sum_repr a)
    simp only [map_sum,map_smul] at hs
    rw [← show ∑ i, b.repr a i • sample p (A.val (b i)) = sample p a.val from hs]
    ext k
    rw [Finset.sum_apply,Matrix.mulVec,dotProduct]
    apply Finset.sum_congr rfl
    intro t _
    change sample p (w t) k * b.repr a t = b.repr a t * sample p (b t).val k
    rw [hw,mul_comm]
  change (table p w)⁻¹.mulVec (sample p a.val) i = _
  rw [← he,Matrix.mulVec_mulVec,Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hp),
    Matrix.one_mulVec]

end TTOrder.FlatRealize
