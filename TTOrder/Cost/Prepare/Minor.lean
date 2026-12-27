module

public import TTOrder.Cost.Prepare.Carry
public import TTOrder.Cost.Recover.Coordinates

/-! Evaluate the pivot minor once on the given train. Normalize the
surviving coefficient matrices by Cramer's rule on its transpose. -/

@[expose] public section
namespace TTOrder.Prepare
open Product Matrix

variable {I K : Type} [Field K] {j p : ℕ} {n : I → ℕ} {w : List I}

def fixed (Z : Channels K n j) (z : Coord n) :
    {w : List I} → {p : ℕ} → Train K n w p → Vector K j p
  | _,_,.nil => fun _ => 1
  | _,_,.cons (i := i) G C => materialize (route G (Z i (z i)) (fixed Z z C))

theorem fixed_eq (Z : Channels K n j) (z : Coord n) (C : Train K n w p) :
    fixed Z z C = carry Z C z := by
  induction C with
  | nil => funext a; simp [fixed,carry,Train.weighted,Matrix.one_apply,Fin.eq_zero]
  | cons G C ih => rw [fixed,materialize_eq,carry_cons,ih]

def unpack : Vector K j 1 →ₗ[K] Mat K j where
  toFun v := Matrix.of fun a b => v ((a,b),0)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def normalized (M : Mat K j) (v : Vector K j 1) : Mat K j :=
  Matrix.of (Recover.store (List.finRange j) (fun _ _ => 0) (fun a =>
    Recover.store (List.finRange j) 0 (fun b =>
      (Recover.quotient M.transpose ((unpack v) a) b).eval)))

noncomputable def scale (M : Mat K j) : Vector K j 1 →ₗ[K] Mat K j where
  toFun v := unpack v * M⁻¹
  map_add' v y := by rw [map_add,add_mul]
  map_smul' r v := by rw [map_smul,Matrix.smul_mul]; rfl

theorem normalized_eq {M : Mat K j} (h : M.det ≠ 0) (v : Vector K j 1) :
    normalized M v = scale M v := by
  ext a b
  rw [normalized,Matrix.of_apply,Recover.store_mem _ _ _ a (List.mem_finRange a),
    Recover.store_mem _ _ _ b (List.mem_finRange b)]
  apply Recover.quotient_eq (show M.transpose.det ≠ 0 by rwa [Matrix.det_transpose])
  have he : scale M v * M = unpack v :=
    Matrix.nonsing_inv_mul_cancel_right _ _ (isUnit_iff_ne_zero.mpr h)
  funext c
  rw [← he,Matrix.mul_apply,Matrix.mulVec,dotProduct]
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

variable [Fintype I] [DecidableEq I] {L R : Finset I} {T : Tensor K n}
  (P : Pivot T L R j)

def channels (B : Finset I) : Channels K n j :=
  fun i x a => weight L (P.a a.1) (weight R (P.b a.2)
    (Function.update P.base i (if i ∈ B then deltaAt (n := n) (i := i) x else P.base i))) i

theorem weights (B : Finset I) (x : Coord n) (a : Channel j) :
    (fun i => channels P B i (x i) a) =
      weight L (P.a a.1) (weight R (P.b a.2) (weight B (fun i => x i) P.base)) := by
  funext i u
  by_cases hL : i ∈ L <;> by_cases hR : i ∈ R <;> by_cases hB : i ∈ B <;>
    simp [channels,weight,hL,hR,hB,deltaAt]

variable (C : Train K n w 1) (Q : Pivot C.eval L R j)

theorem carry_eq (hn : w.Nodup) (ha : w.toFinset = Finset.univ)
    (B : Finset I) (x : Coord n) :
    unpack (carry (channels Q B) C x) =
      (Q.A (weight B (fun i => x i) Q.base)).submatrix Q.a Q.b := by
  ext a b
  change C.weighted (fun i => channels Q B i (x i) (a,b)) 0 0 = _
  rw [weights,Oracle.weighted_eval C hn ha]
  rfl

def minor (z : Coord n) : Mat K j := unpack (fixed (channels Q ∅) z C)

theorem minor_eq (hn : w.Nodup) (ha : w.toFinset = Finset.univ) (z : Coord n) :
    minor C Q z = Q.minor := by
  rw [minor,fixed_eq,carry_eq C Q hn ha]
  have he : weight ∅ (fun i => z i) Q.base = Q.base := by funext i t; simp [weight]
  rw [he]
  rfl

end TTOrder.Prepare
