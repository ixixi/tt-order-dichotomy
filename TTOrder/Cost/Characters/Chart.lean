module

public import TTOrder.Cost.Characters
import Mathlib.Tactic.Ring

/-! Coordinates from a nonscalar matrix. A single off-diagonal
entry or a difference of two diagonal entries detects such a matrix.
The resulting formula works also in characteristic two. -/

@[expose] public section
namespace TTOrder.Characters

open Module

abbrev Mat (K : Type) (j : ℕ) := Matrix (Fin j) (Fin j) K
abbrev Site (j : ℕ) := Fin j × Fin j × Fin j

variable {K : Type} [Field K] {j : ℕ}

def delta (p : Site j) (Y : Mat K j) : K :=
  Y p.2.1 p.2.2 - (1 : Mat K j) p.2.1 p.2.2 * Y p.1 p.1

def coord (p : Site j) (Z Y : Mat K j) : K × K :=
  let v := delta p Y / delta p Z
  (Y p.1 p.1 - v * Z p.1 p.1,v)

def poly (p : Site j) (Z : Mat K j) : K × K := coord p Z (Z * Z)

def value (p : Site j) (Z : Mat K j) (t : K) (Y : Mat K j) : K :=
  (coord p Z Y).1 + (coord p Z Y).2 * t

def IsRoot (c : K × K) (t : K) : Prop := t * t = c.1 + c.2 * t

variable {A : Subalgebra K (Mat K j)} {Z : A} {p : Site j}

theorem coord_apply (hz : delta p Z.val ≠ 0) (u v : K) :
    coord p Z.val (u • (1 : A) + v • Z).val = (u,v) := by
  have h : delta p (u • (1 : A) + v • Z).val = v * delta p Z.val := by
    simp only [delta,Subalgebra.coe_add,Subalgebra.coe_smul,Subalgebra.coe_one,
      Matrix.add_apply,Matrix.smul_apply,Matrix.one_apply_eq,smul_eq_mul]
    ring
  simp only [coord,h,mul_div_cancel_right₀ _ hz]
  simp only [Subalgebra.coe_add,Subalgebra.coe_smul,
    Subalgebra.coe_one,Matrix.add_apply,Matrix.smul_apply,Matrix.one_apply_eq,smul_eq_mul,
    mul_one,add_sub_cancel_right]

theorem resolve (ha : finrank K A = 2) (hz : delta p Z.val ≠ 0) (Y : A) :
    (coord p Z.val Y.val).1 • (1 : A) + (coord p Z.val Y.val).2 • Z = Y := by
  let F : (K × K) →ₗ[K] A :=
    (LinearMap.fst K K K).smulRight 1 + (LinearMap.snd K K K).smulRight Z
  have hi : Function.LeftInverse (fun Y : A => coord p Z.val Y.val) F :=
    fun x => coord_apply hz x.1 x.2
  have hd : finrank K (K × K) = finrank K A := by rw [finrank_prod,finrank_self,ha]
  have hsur := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd).mp hi.injective
  exact (hi.rightInverse_of_surjective hsur) Y

theorem value_eq (ha : finrank K A = 2) (hz : delta p Z.val ≠ 0)
    (χ : A →ₐ[K] K) (Y : A) : value p Z.val (χ Z) Y.val = χ Y := by
  have h := congrArg χ (resolve ha hz Y)
  simpa only [value,map_add,map_smul,map_one,smul_eq_mul,mul_one] using h

theorem isRoot (ha : finrank K A = 2) (hz : delta p Z.val ≠ 0)
    (χ : A →ₐ[K] K) : IsRoot (poly p Z.val) (χ Z) := by
  have h := value_eq ha hz χ (Z * Z)
  rw [map_mul] at h
  exact h.symm

def linear (p : Site j) (Z : A) (t : K) : A →ₗ[K] K where
  toFun Y := value p Z.val t Y.val
  map_add' x y := by
    simp only [value,coord,delta,Subalgebra.coe_add,Matrix.add_apply,div_eq_mul_inv]
    ring
  map_smul' a y := by
    simp only [value,coord,delta,Subalgebra.coe_smul,Matrix.smul_apply,
      RingHom.id_apply,smul_eq_mul,div_eq_mul_inv]
    ring

theorem of_root (ha : finrank K A = 2) (hz : delta p Z.val ≠ 0)
    {t : K} (ht : IsRoot (poly p Z.val) t) :
    ∃ χ : A →ₐ[K] K, χ Z = t ∧ ∀ Y : A, value p Z.val t Y.val = χ Y := by
  let f := linear p Z t
  have hv (u v : K) : f (u • (1 : A) + v • Z) = u + v * t := by
    change value _ _ _ _ = _
    rw [value,coord_apply hz]
  have h₁ : f 1 = 1 := by simpa using hv 1 0
  have hZ : f Z = t := by simpa using hv 0 1
  have h₂ : f (Z*Z) = t*t := ht.symm
  have hm (X Y : A) : f (X*Y) = f X * f Y := by
    rw [← resolve ha hz X,← resolve ha hz Y]
    simp only [add_mul,mul_add,smul_mul_assoc,mul_smul_comm,
      one_mul,mul_one,map_add,map_smul,h₁,hZ,h₂,smul_eq_mul]
    ring
  exact ⟨AlgHom.ofLinearMap f h₁ hm,hZ,fun _ => rfl⟩

theorem exists_site (ha : finrank K A = 2) {L : List (Mat K j)}
    (hL : Submodule.span K {Y | Y ∈ L} = A.toSubmodule) :
    ∃ Z ∈ L, ∃ p : Site j, delta p Z ≠ 0 := by
  by_contra! he
  let f := (LinearMap.id : K →ₗ[K] K).smulRight (1 : Mat K j)
  have h : A.toSubmodule ≤ LinearMap.range f := by
    rw [← hL,Submodule.span_le]
    intro Y hY
    rcases isEmpty_or_nonempty (Fin j) with hi | hn
    · exact ⟨0,by ext i; exact isEmptyElim i⟩
    obtain ⟨i⟩ := hn
    refine ⟨Y i i,?_⟩
    ext r c
    change Y i i * (1 : Mat K j) r c = Y r c
    rw [mul_comm]
    exact (sub_eq_zero.mp (he Y hY (i,r,c))).symm
  have hle : finrank K A ≤ finrank K K := (Submodule.finrank_mono h).trans f.finrank_range_le
  rw [finrank_self,ha] at hle
  omega

end TTOrder.Characters
