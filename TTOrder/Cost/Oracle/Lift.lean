module

public import TTOrder.Cost.Oracle.Contract

/-! Evaluate a signed determinant by a sweep with one copy of the
permutation index and j copies of the bond. Each physical axis has
one local table for all entries of the determinant. -/

@[expose] public section
namespace TTOrder.Oracle

variable {K I : Type} [Field K] {n : I → ℕ} {j p q m : ℕ} {w : List I}

abbrev SlotTable (K : Type) (j m : ℕ) := Fin j → Fin j → Fin m → K
abbrev LiftIndex (j p : ℕ) := Equiv.Perm (Fin j) × (Fin j → Fin p)
abbrev LiftState (K : Type) (j p : ℕ) := LiftIndex j p → K

theorem lift_width (j p : ℕ) : Fintype.card (LiftIndex j p) = j.factorial * p ^ j := by
  rw [Fintype.card_prod,Fintype.card_perm,Fintype.card_fun,Fintype.card_fin,Fintype.card_fin]

def localMatrix (G : Fin m → Matrix (Fin p) (Fin q) K) (u : SlotTable K j m)
    (a b : Fin j) : Matrix (Fin p) (Fin q) K :=
  ∑ v, u a b v • G v

def shift (G : Fin m → Matrix (Fin p) (Fin q) K) (u : SlotTable K j m) :
    LiftState K j q →ₗ[K] LiftState K j p where
  toFun v x := ∑ y : Fin j → Fin q,
    (∏ b, localMatrix G u (x.1 b) b (x.2 b) (y b)) * v (x.1,y)
  map_add' v w := by
    funext x
    simp only [Pi.add_apply,mul_add,Finset.sum_add_distrib]
  map_smul' c v := by
    funext x
    simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro y _
    rw [mul_left_comm]

def readout (K : Type) [Field K] (j : ℕ) : LiftState K j 1 →ₗ[K] K where
  toFun v := ∑ σ : Equiv.Perm (Fin j), (↑(↑(Equiv.Perm.sign σ) : ℤ) : K) * v (σ,fun _ => 0)
  map_add' v w := by simp only [Pi.add_apply,mul_add,Finset.sum_add_distrib]
  map_smul' c v := by
    simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro σ _
    rw [mul_left_comm]

def bundle (C : Train K n w p) (u : ∀ i, SlotTable K j (n i)) : LiftState K j p :=
  fun x => ∏ b, C.weighted (fun i => u i (x.1 b) b) (x.2 b) 0

theorem bundle_nil (u : ∀ i, SlotTable K j (n i)) :
    bundle Train.nil u = 1 := by
  funext x
  simp [bundle,Train.weighted,Matrix.one_apply,Subsingleton.elim (α := Fin 1) (x.2 _) 0]

theorem bundle_cons {i : I} (G : Fin (n i) → Matrix (Fin p) (Fin q) K)
    (C : Train K n w q) (u : ∀ i, SlotTable K j (n i)) :
    bundle (.cons G C) u = shift G (u i) (bundle C u) := by
  funext x
  simp only [bundle,Train.weighted,Matrix.mul_apply,Fintype.prod_sum,Finset.prod_mul_distrib]
  rfl

variable [Fintype I] [DecidableEq I]

theorem bundle_det (C : Train K n w 1) (hn : w.Nodup) (hall : w.toFinset = Finset.univ)
    (u : ∀ i, SlotTable K j (n i)) :
    readout K j (bundle C u) =
      (Matrix.of fun a b => scalar C.eval (fun i => u i a b)).det := by
  rw [Matrix.det_apply']
  simp only [readout,LinearMap.coe_mk,AddHom.coe_mk,bundle,Matrix.of_apply,weighted_eval C hn hall]

theorem bundle_test (C : Train K n w 1) (hn : w.Nodup) (hall : w.toFinset = Finset.univ)
    (L R : Finset I) (u v : Fin j → Covectors K n) (z : Covectors K n) :
    readout K j (bundle C (fun i a b => probes u v z L R a b i)) =
      (testMatrix C.eval L R u v z).det :=
  bundle_det C hn hall _

end TTOrder.Oracle
