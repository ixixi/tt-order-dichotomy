module

public import TTOrder.Cost.FlatRealize.Basic

/-! Write the regular action in the supplied basis. For a character
test append one scalar diagonal entry. Both maps are linear on every
matrix, including inputs outside the algebra times the pivot. -/

@[expose] public section
namespace TTOrder.FlatRealize

open Module
open Prepare (Mat)
variable {K F : Type} [Field K] [Field F] {r j : ℕ}

noncomputable def action (p : Chart j r) (b : Fin r → Mat K j) (M : Mat K j) :
    Mat K j →ₗ[K] Mat K r where
  toFun X := Matrix.of fun u v => read p b (X * M⁻¹ * b v) u
  map_add' X Y := by
    ext u v
    simp [Matrix.add_mul]
  map_smul' a X := by
    ext u v
    simp

noncomputable def scalar (p : Chart j r) (b : Fin r → Mat K j) (M : Mat K j) (c : Fin r → K) :
    Mat K j →ₗ[K] K where
  toFun X := ∑ i, read p b (X * M⁻¹) i * c i
  map_add' X Y := by simp [add_mul,Finset.sum_add_distrib]
  map_smul' a X := by simp [Finset.mul_sum,mul_assoc]

def index : Fin 2 ⊕ Fin 1 ≃ Fin 3 := finSumFinEquiv

noncomputable def plus (p : Chart j 2) (b : Fin 2 → Mat K j) (M : Mat K j) (c : Fin 2 → K) :
    Mat K j →ₗ[K] Mat K 3 where
  toFun X := (Matrix.fromBlocks (action p b M X) 0 0
    (Matrix.of fun _ _ : Fin 1 => scalar p b M c X)).submatrix index.symm index.symm
  map_add' X Y := by
    ext i k
    simp only [Matrix.submatrix_apply,Matrix.add_apply,map_add]
    cases index.symm i <;> cases index.symm k <;> simp
  map_smul' a X := by
    ext i k
    simp only [Matrix.submatrix_apply,Matrix.smul_apply,map_smul,RingHom.id_apply]
    cases index.symm i <;> cases index.symm k <;> simp

variable {A : Subalgebra F (Mat F j)} {M : Mat F j}

theorem action_eq (p : Chart j r) (b : Basis (Fin r) F A)
    {w : Fin r → Mat F j} (hw : ∀ i, (b i).val = w i)
    (hp : (table p w).det ≠ 0) (hm : IsUnit M.det) (a : A) :
    action p w M (a.val * M) = LinearMap.toMatrix b b (Algebra.lmul F A a) := by
  ext u v
  change read p w (a.val * M * M⁻¹ * w v) u = _
  rw [Matrix.mul_nonsing_inv_cancel_right _ _ hm,← hw,← Subalgebra.coe_mul,
    read_basis p b hw hp,LinearMap.toMatrix_apply]
  rfl

theorem scalar_eq (p : Chart j r) (b : Basis (Fin r) F A)
    {w : Fin r → Mat F j} (hw : ∀ i, (b i).val = w i)
    (hp : (table p w).det ≠ 0) (hm : IsUnit M.det) (χ : A →ₐ[F] F) (a : A) :
    scalar p w M (χ ∘ b) (a.val * M) = χ a := by
  change ∑ i, read p w (a.val * M * M⁻¹) i * χ (b i) = _
  simp only [Matrix.mul_nonsing_inv_cancel_right _ _ hm,read_basis p b hw hp]
  simpa only [map_sum,map_smul,smul_eq_mul] using congrArg χ (b.sum_repr a)

theorem plus_eq (p : Chart j 2) (b : Basis (Fin 2) F A)
    {w : Fin 2 → Mat F j} (hw : ∀ i, (b i).val = w i)
    (hp : (table p w).det ≠ 0) (hm : IsUnit M.det) (χ : A →ₐ[F] F) (a : A) :
    let e := (b.prod (Basis.singleton (Fin 1) F)).reindex index
    plus p w M (χ ∘ b) (a.val * M) =
      LinearMap.toMatrix e e ((Algebra.lmul F A a).prodMap (Algebra.lmul F F (χ a))) := by
  let d := b.prod (Basis.singleton (Fin 1) F)
  let f := (Algebra.lmul F A a).prodMap (Algebra.lmul F F (χ a))
  have he : LinearMap.toMatrix (d.reindex index) (d.reindex index) f =
      (LinearMap.toMatrix d d f).submatrix index.symm index.symm := by
    ext i k
    simp only [LinearMap.toMatrix_apply,Basis.reindex_apply,Basis.repr_reindex_apply,
      Matrix.submatrix_apply]
  change (Matrix.fromBlocks (action p w M (a.val * M)) 0 0
    (Matrix.of fun _ _ : Fin 1 => scalar p w M (χ ∘ b) (a.val * M))).submatrix index.symm index.symm =
      LinearMap.toMatrix (d.reindex index) (d.reindex index) f
  rw [he,action_eq p b hw hp hm,scalar_eq p b hw hp hm]
  simp only [d,f,LinearMap.toMatrix_prodMap]
  have hline : LinearMap.toMatrix (Basis.singleton (Fin 1) F) (Basis.singleton (Fin 1) F)
      (Algebra.lmul F F (χ a)) = Matrix.of (fun _ _ : Fin 1 => χ a) := by
    ext; simp [LinearMap.toMatrix_apply]
  rw [hline]

variable (φ : K →+* F)

theorem action_map (p : Chart j r) (b : Fin r → Mat K j) (M : Mat K j)
    (hp : (table p b).det ≠ 0) (hm : M.det ≠ 0) (X : Mat K j) :
    φ.mapMatrix (action p b M X) =
      action p (φ.mapMatrix ∘ b) (φ.mapMatrix M) (φ.mapMatrix X) := by
  ext u v
  change φ (read p b (X * M⁻¹ * b v) u) =
    read p (φ.mapMatrix ∘ b) (φ.mapMatrix X * (φ.mapMatrix M)⁻¹ * φ.mapMatrix (b v)) u
  rw [read_map φ p b hp,map_mul φ.mapMatrix,map_mul φ.mapMatrix,inverse_map φ M hm]

theorem scalar_map (p : Chart j r) (b : Fin r → Mat K j) (M : Mat K j) (c : Fin r → K)
    (hp : (table p b).det ≠ 0) (hm : M.det ≠ 0) (X : Mat K j) :
    φ (scalar p b M c X) =
      scalar p (φ.mapMatrix ∘ b) (φ.mapMatrix M) (φ ∘ c) (φ.mapMatrix X) := by
  change φ (∑ i, read p b (X * M⁻¹) i * c i) =
    ∑ i, read p (φ.mapMatrix ∘ b) (φ.mapMatrix X * (φ.mapMatrix M)⁻¹) i * φ (c i)
  simp only [map_sum,map_mul,read_map φ p b hp,inverse_map φ M hm]

theorem plus_map (p : Chart j 2) (b : Fin 2 → Mat K j) (M : Mat K j) (c : Fin 2 → K)
    (hp : (table p b).det ≠ 0) (hm : M.det ≠ 0) (X : Mat K j) :
    φ.mapMatrix (plus p b M c X) =
      plus p (φ.mapMatrix ∘ b) (φ.mapMatrix M) (φ ∘ c) (φ.mapMatrix X) := by
  ext i k
  have ha := action_map φ p b M hp hm X
  have hs := scalar_map φ p b M c hp hm X
  simp only [plus,LinearMap.coe_mk,AddHom.coe_mk,RingHom.mapMatrix_apply,
    Matrix.map_apply,Matrix.submatrix_apply]
  cases index.symm i <;> cases index.symm k
  · exact congrFun (congrFun ha _) _
  · exact map_zero φ
  · exact map_zero φ
  · exact hs

end TTOrder.FlatRealize
