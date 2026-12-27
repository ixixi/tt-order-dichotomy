module

public import TTOrder.Cost.Fixed.Rank
public import TTOrder.Cost.Oracle.Lift
public import TTOrder.Cost.Height.Cramer

/-! Local equations for a cut of an unrestricted train. A tuple of j
physical values at each position represents the rows or columns of a
minor, according to the side of the cut. -/

@[expose] public section
namespace TTOrder.Local

open Oracle Fixed

variable {K I : Type} [Field K] [DecidableEq I] {n : I → ℕ}
  {w : List I} {p q j m : ℕ}

def point (C : Train K n w p) (S : Finset I) (u : Choices n j) : LiftState K j p :=
  fun x => ∏ a, C.run (pick S u (x.1 a) a) (x.2 a) 0

def move (G : Fin m → Matrix (Fin p) (Fin q) K) (l : Bool) (z : Fin j → Fin m) :
    LiftState K j q →ₗ[K] LiftState K j p where
  toFun v x := ∑ y : Fin j → Fin q,
    (∏ a, G (z (if l then x.1 a else a)) (x.2 a) (y a)) * v (x.1,y)
  map_add' v w := by ext; simp [mul_add,Finset.sum_add_distrib]
  map_smul' c v := by
    funext x
    simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply,Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem point_nil (S : Finset I) (u : Choices n j) :
    point (K := K) .nil S u = 1 := by
  funext x
  simp [point,Train.run,Matrix.one_apply,Subsingleton.elim (α := Fin 1) (x.2 _) 0]

theorem point_cons {i : I} (G : Fin (n i) → Matrix (Fin p) (Fin q) K)
    (C : Train K n w q) (S : Finset I) (u : Choices n j) :
    point (.cons G C) S u = move G (decide (i ∈ S)) (u i) (point C S u) := by
  funext x
  simp only [point,Train.run,Matrix.mul_apply,Fintype.prod_sum,Finset.prod_mul_distrib,
    move,LinearMap.coe_mk,AddHom.coe_mk,decide_eq_true_eq,pick]

theorem point_update (C : Train K n w q) (S : Finset I) (u : Choices n j)
    {i : I} (hi : i ∉ w) (z : Fin j → Fin (n i)) :
    point C S (Function.update u i z) = point C S u := by
  funext x
  refine Finset.prod_congr rfl fun a _ => ?_
  have he := C.run_congr (x := pick S (Function.update u i z) (x.1 a) a)
    (y := pick S u (x.1 a) a) (by
      intro t ht
      have h : t ≠ i := by rintro rfl; contradiction
      simp [pick,h])
  rw [he]

theorem point_readout (C : Train K n w 1) (S : Finset I) (u : Choices n j) :
    readout K j (point C S u) = (values C.eval S u).det := by
  rw [Matrix.det_apply']
  simp only [readout,LinearMap.coe_mk,AddHom.coe_mk,point,values,Matrix.of_apply,Train.eval]

variable [Fintype I]

theorem select (C : Train K n w p) (S : Finset I) (j : ℕ) :
    ∃ r ≤ j.factorial * p ^ j, ∃ v : Fin r → Choices n j,
      LinearIndependent K (fun a => point C S (v a)) ∧
      ∀ u : Choices n j, ∃ c : Fin r → K,
        ∑ a, c a • point C S (v a) = point C S u := by
  classical
  let A : Matrix (Choices n j) (LiftIndex j p) K := Matrix.of (point C S)
  obtain ⟨f,_,hs,hi⟩ := row_basis A
  refine ⟨A.rank,A.rank_le_card_width.trans (lift_width j p).le,f,hi,fun u => ?_⟩
  apply (Submodule.mem_span_range_iff_exists_fun K (v := A.row ∘ f)).mp
  rw [hs]
  exact Submodule.subset_span ⟨u,rfl⟩

end TTOrder.Local
