module

public import TTOrder.Cost.Auxiliary.Batch
public import TTOrder.Upper.Auxiliary

/-! Linear coordinates for an action of size three. For a k by k
pivot the channel index runs through its k² selected entries. Only
the endpoint coefficients use the choice of a linear extension. -/

@[expose] public section
namespace TTOrder.Auxiliary

open Product Product.Placement

/-- Both the regular action and the sum with a character are linear
in the input algebra element. -/
noncomputable def Three.linear {K A : Type} [Field K] [Ring A] [Algebra K A]
    [FiniteDimensional K A] (t : Three K A) : A →ₗ[K] Mat K where
  toFun := t.matrix
  map_add' := by
    intro a b
    cases t <;> simp only [Three.matrix,Three.onBasis,map_add,LinearMap.prodMap_add]
  map_smul' := by
    intro x a
    cases t <;> simp only [Three.matrix,Three.onBasis,map_smul,LinearMap.prodMap_smul,
      RingHom.id_apply]

namespace Compressed

variable {I K : Type} [Fintype I] [DecidableEq I] [Field K] {n : I → ℕ}
  {T : Tensor K n} {C D : Finset I} {k : ℕ}
  (p : Pivot T C D k) {A : Subalgebra K (Matrix (Fin k) (Fin k) K)}

def weights (B : Finset I) : Batch.Weights K n (k*k) :=
  fun j i u =>
    let ab := finProdFinEquiv.symm j
    let z : Covectors K n :=
      splice B (rest p (Function.update (fun _ => none) i (finSuccEquiv (n i) u))) p.base
    weight C (p.a ab.1) (weight D (p.b ab.2) z) i

theorem cov_weights (B : Finset I) (x : Coord (size n)) (a b : Fin k) :
    Batch.cov (weights p B) x (finProdFinEquiv (a,b)) =
      weight C (p.a a) (weight D (p.b b) (splice B (rest p (labels x)) p.base)) := by
  funext i v
  simp only [Batch.cov,weights,Equiv.symm_apply_apply]
  by_cases hc : i ∈ C <;> by_cases hd : i ∈ D <;> by_cases hb : i ∈ B <;>
    simp [weight,hc,hd,splice,hb,rest,labels]

noncomputable def anchor (p : Pivot T C D k) (A : Subalgebra K (Matrix (Fin k) (Fin k) K)) :
    A →ₗ[K] Matrix (Fin k) (Fin k) K where
  toFun a := a.val * p.minor
  map_add' a b := Matrix.add_mul a.val b.val _
  map_smul' s a := Matrix.smul_mul s a.val _

theorem anchor_injective : Function.Injective (anchor p A) := by
  intro a b hab
  change a.val * p.minor = b.val * p.minor at hab
  apply Subtype.ext
  have h := congrArg (· * p.minor⁻¹) hab
  rwa [Matrix.mul_nonsing_inv_cancel_right _ _ p.unit_det,
    Matrix.mul_nonsing_inv_cancel_right _ _ p.unit_det] at h

theorem extension (t : Three K A) :
    ∃ L : Matrix (Fin k) (Fin k) K →ₗ[K] Mat K,
      ∀ a : A, L (a.val * p.minor) = t.matrix a := by
  obtain ⟨g,hg⟩ := (anchor p A).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (anchor_injective p))
  refine ⟨t.linear.comp g,fun a => ?_⟩
  have he : g (a.val * p.minor) = a := LinearMap.congr_fun hg a
  exact congrArg t.matrix he

omit [Fintype I] [DecidableEq I] in
theorem expand (L : Matrix (Fin k) (Fin k) K →ₗ[K] Mat K) (M : Matrix (Fin k) (Fin k) K)
    (u v : Fin 3) :
    L M u v = ∑ a, ∑ b, M a b * L (Matrix.single a b 1) u v := by
  have h : M = ∑ a, ∑ b, M a b • Matrix.single a b (1 : K) := by
    simpa only [Matrix.smul_single,smul_eq_mul,mul_one] using Matrix.matrix_eq_sum_single M
  calc
    L M u v = L (∑ a, ∑ b, M a b • Matrix.single a b (1 : K)) u v :=
      congrArg (fun N => L N u v) h
    _ = _ := by simp only [map_sum,map_smul,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul]

noncomputable def output (t : Three K A) (j : Fin (k*k)) : Mat K :=
  let ab := finProdFinEquiv.symm j
  (extension p t).choose (Matrix.single ab.1 ab.2 1)

variable {w : List I} (R : Train K n w 1) (P : Pivot R.eval C D k)
  {H F : Finset (Finset I)}

noncomputable def build (B : Finset I) (t : Three K A) :
    Train K (size n) (Batch.word w) 1 :=
  Batch.build (weights P B) (output P t) R

theorem eval (hf : UniformFamily P.V H F A) {B : Finset I} (hb : B ∈ F)
    (t : Three K A) (hn : w.Nodup) (ha : w.toFinset = Finset.univ) :
    (build R P B t).eval = tensor (value hf B t) := by
  funext x
  let a : A := ⟨P.factor B (rest P (labels x)),hf.contains B hb (P.factor_mem _ _)⟩
  have he : a.val * P.minor = (P.A (splice B (rest P (labels x)) P.base)).submatrix P.a P.b :=
    Matrix.nonsing_inv_mul_cancel_right _ _ P.unit_det
  rw [build,Batch.build_eval,tensor,value_selected hf hb]
  have h := (extension P t).choose_spec a
  rw [he] at h
  change _ = t.matrix a _ _
  erw [← h,expand,← finProdFinEquiv.sum_comp,Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [cov_weights,Oracle.weighted_eval R hn ha]
  simp only [output,Equiv.symm_apply_apply]
  rfl

end Compressed
end TTOrder.Auxiliary
