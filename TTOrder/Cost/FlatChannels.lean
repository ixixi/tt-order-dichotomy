module

public import TTOrder.Cost.FlatChannels.Height

/-! Scalar extension of the retained coefficient matrices. The pivot
and the fixed covectors outside the block are extended together. -/

@[expose] public section
namespace TTOrder.FlatChannels

open RawBasis Submodule
open Prepare (Data Mat)

variable {K F : Type} [Field K] [Field F] {j d : ℕ} {n : Fin d → ℕ}
  {L R B : Finset (Fin d)} {T : Tensor K n} {D : Data K n L R j} {hd : Disjoint L R}

theorem minor_map (φ : K →+* F) (hv : D.Valid T hd) :
    ((D.map φ).pivot (fun x => φ (T x)) hd (hv.map φ)).minor =
      φ.mapMatrix (D.pivot T hd hv).minor := by
  simp only [Product.Pivot.minor,Product.Pivot.A,Data.pivot,Data.map,Oracle.contracted_map]
  rfl

theorem coefficient_map (φ : K →+* F) (hv : D.Valid T hd) (x : Cells n B) :
    ((D.map φ).pivot (fun x => φ (T x)) hd (hv.map φ)).coefficient B x =
      φ.mapMatrix ((D.pivot T hd hv).coefficient B x) := by
  let M := (D.pivot T hd hv).minor
  have hi : (φ.mapMatrix M)⁻¹ = φ.mapMatrix M⁻¹ := by
    apply Matrix.inv_eq_left_inv
    rw [← map_mul,Matrix.nonsing_inv_mul M (isUnit_iff_ne_zero.mpr (D.pivot T hd hv).det),map_one]
  have hw : weight B x (D.map φ).base = fun i k => φ (weight B x D.base i k) := by
    funext i k
    by_cases h : i ∈ B <;> simp [Data.map,weight,h,apply_ite φ]
  rw [Product.Pivot.coefficient,Product.Pivot.F,minor_map φ hv,hi,Product.Pivot.coefficient,
    Product.Pivot.F,map_mul]
  congr 1
  change (contracted (fun x => φ (T x)) L R hd (weight B x (D.map φ).base)).submatrix D.a D.b = _
  rw [hw,Oracle.contracted_map]
  rfl

theorem span_map (φ : K →+* F) {A : Set (Mat K j)} {a : Mat K j} (h : a ∈ span K A) :
    φ.mapMatrix a ∈ span F (φ.mapMatrix '' A) := by
  induction h using Submodule.span_induction with
  | mem a ha => exact subset_span ⟨a,ha,rfl⟩
  | zero => simp
  | add a b _ _ ha hb => rw [map_add]; exact add_mem ha hb
  | smul r a _ ha =>
    have he : φ.mapMatrix (r • a) = φ r • φ.mapMatrix a := by
      ext
      simp [RingHom.mapMatrix_apply]
    rw [he]
    exact smul_mem _ _ ha

theorem space_map (φ : K →+* F) (hv : D.Valid T hd)
    (hl : Disjoint L B) (hr : Disjoint R B) {v : List (Mat K j)}
    (hs : Prepare.space v = (D.pivot T hd hv).V B) :
    Prepare.space (v.map φ.mapMatrix) =
      ((D.map φ).pivot (fun x => φ (T x)) hd (hv.map φ)).V B := by
  have he : {a | a ∈ v.map φ.mapMatrix} = φ.mapMatrix '' {a | a ∈ v} := by
    ext; simp
  have hf : Set.range (((D.map φ).pivot (fun x => φ (T x)) hd (hv.map φ)).coefficient B) =
      φ.mapMatrix '' Set.range ((D.pivot T hd hv).coefficient B) := by
    rw [← Set.range_comp]
    exact congrArg Set.range (funext (coefficient_map φ hv))
  rw [Prepare.space,he,Product.Pivot.coefficient_span _ hl hr.symm,hf]
  rw [Prepare.space,Product.Pivot.coefficient_span _ hl hr.symm] at hs
  refine le_antisymm (span_le.mpr ?_) (span_le.mpr ?_)
  · rintro _ ⟨a,ha,rfl⟩
    apply span_map
    rw [← hs]
    exact subset_span ha
  · rintro _ ⟨a,ha,rfl⟩
    apply span_map
    rw [hs]
    exact subset_span ha

end TTOrder.FlatChannels
