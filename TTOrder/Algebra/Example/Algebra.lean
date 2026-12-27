module

public import TTOrder.Algebra.Orbit
public import Mathlib.Algebra.TrivSqZeroExt.Basic

/-! The three-dimensional algebra in the switching example. Coordinates
are taken in the basis (1,u,v) and its dual. -/

@[expose] public section
namespace TTOrder.SwitchExample

open Module TrivSqZeroExt

abbrev Label := Fin 3
abbrev A (K : Type) := TrivSqZeroExt K (K × K)

variable (K : Type) [Field K]

def u : A K := inr (1,0)
def v : A K := inr (0,1)

def coords : A K ≃ₗ[K] (Label → K) where
  toFun a i := if i = 0 then a.fst else if i = 1 then a.snd.1 else a.snd.2
  invFun x := (x 0, x 1, x 2)
  map_add' a b := by funext i; simp only [Pi.add_apply]; split_ifs <;> rfl
  map_smul' r a := by funext i; simp only [Pi.smul_apply]; split_ifs <;> rfl
  left_inv a := rfl
  right_inv x := by
    funext i
    rcases ((by decide : ∀ j : Fin 3, j = 0 ∨ j = 1 ∨ j = 2) i) with rfl | rfl | rfl <;> rfl

noncomputable def basis : Basis Label K (A K) :=
  (Pi.basisFun K Label).map (coords K).symm

@[simp] theorem basis_zero : basis K 0 = 1 := by
  simp [basis,coords,Pi.basisFun_apply]
  rfl

@[simp] theorem basis_one : basis K 1 = u K := by
  simp [basis,coords,Pi.basisFun_apply]
  rfl

@[simp] theorem basis_two : basis K 2 = v K := by
  simp [basis,coords,Pi.basisFun_apply]
  rfl

theorem dimension : finrank K (A K) = 3 := by
  rw [(coords K).finrank_eq, finrank_pi, Fintype.card_fin]

noncomputable def character := fstHom K K (K × K)

theorem square_zero : SquareZeroPlane (character K) := by
  let : FiniteDimensional K (A K) := Module.finite_of_finrank_pos (by rw [dimension]; decide)
  constructor
  · have hf : Function.Surjective (character K).toLinearMap := fun a => ⟨inl a,rfl⟩
    have h := LinearMap.finrank_range_add_finrank_ker (character K).toLinearMap
    rw [LinearMap.range_eq_top.mpr hf,finrank_top,finrank_self,dimension] at h
    omega
  · intro a b ha hb
    change a.fst = 0 at ha
    change b.fst = 0 at hb
    have h₁ : a = inr a.snd := Prod.ext ha rfl
    have h₂ : b = inr b.snd := Prod.ext hb rfl
    rw [h₁,h₂,inr_mul_inr]

/-- The entries of multiplication on the regular module. -/
noncomputable def reg (a : A K) : Matrix Label Label K :=
  Matrix.of fun i j => (basis K).dualBasis i ((Algebra.lmul K (A K)) a (basis K j))

/-- The entries of the dual action, in the dual basis. -/
noncomputable def dual (a : A K) : Matrix Label Label K :=
  Matrix.of fun i j => dualRegularAction a ((basis K).dualBasis j) (basis K i)

theorem dual_eq (a : A K) : dual K a = (reg K a).transpose := rfl

end TTOrder.SwitchExample
