module

public import TTOrder.Cost.SweepWork.Dense

/-! Explicit scalar expressions for one lifted update and the signed
sum. The charge includes decoding each sparse probe afresh at every
use. Permutation signs are constants of the fixed minor test. -/

@[expose] public section
namespace TTOrder.SweepWork
open Oracle Encoding

variable {K I : Type} [Field K] {n : I → ℕ} {j m p q : ℕ}

def factor (G : Core K m p q) (u : Probe K j m) (x : LiftIndex j p)
    (y : Fin j → Fin q) (b : Fin j) : Term K :=
  Term.sum (enum (Fin m)) fun v => .mul (u (x.1 b) b v) (.val (G v (x.2 b) (y b)))

def product (G : Core K m p q) (u : Probe K j m) (x : LiftIndex j p)
    (y : Fin j → Fin q) : Term K :=
  Term.prod (enum (Fin j)) (factor G u x y)

def entry (G : Core K m p q) (u : Probe K j m) (v : LiftState K j q)
    (x : LiftIndex j p) : Term K :=
  Term.sum (enum (Fin j → Fin q)) fun y => .mul (product G u x y) (.val (v (x.1,y)))

def terminal (v : LiftState K j 1) : Term K :=
  Term.sum (enum (Equiv.Perm (Fin j))) fun σ =>
    .mul (.val (↑(↑(Equiv.Perm.sign σ) : ℤ) : K)) (.val (v (σ,fun _ => 0)))

theorem factor_eval (G : Core K m p q) (u : Probe K j m) (x : LiftIndex j p)
    (y : Fin j → Fin q) (b : Fin j) :
    (factor G u x y b).eval = localMatrix G (values u) (x.1 b) b (x.2 b) (y b) := by
  rw [factor,enum_sum,localMatrix,Matrix.sum_apply]
  rfl

theorem entry_eval (G : Core K m p q) (u : Probe K j m) (v : LiftState K j q)
    (x : LiftIndex j p) :
    (entry G u v x).eval = shift G (values u) v x := by
  simp only [entry,enum_sum,Term.eval,product,enum_prod,factor_eval]
  rfl

theorem terminal_eval (v : LiftState K j 1) :
    (terminal v).eval = readout K j v := by
  rw [terminal,enum_sum]
  rfl

theorem terminal_ops (v : LiftState K j 1) :
    (terminal v).ops ≤ j.factorial * 2 := by
  refine (Term.sum_ops _ (c := 1) (fun _ => le_rfl)).trans ?_
  rw [enum_size,Fintype.card_perm,Fintype.card_fin]

def cellOps (j m q : ℕ) := q^j * ((j * (m * ((j+1)+1) + 1) + 1) + 1)

theorem entry_ops (G : Core K m p q) (u : Probe K j m) (v : LiftState K j q)
    (x : LiftIndex j p) (h : ∀ a b t, (u a b t).ops ≤ j) :
    (entry G u v x).ops ≤ cellOps j m q := by
  have hf (y b) : (factor G u x y b).ops ≤ m * ((j+1)+1) := by
    refine (Term.sum_ops _ (c := j+1) ?_).trans (by rw [enum_size,Fintype.card_fin])
    intro t
    simp only [Term.ops,add_zero]
    exact Nat.succ_le_succ (h _ _ _)
  have hp (y) : (product G u x y).ops ≤ j * (m * ((j+1)+1) + 1) := by
    refine (Term.prod_ops _ (hf y)).trans ?_
    rw [enum_size,Fintype.card_fin]
  unfold cellOps
  refine (Term.sum_ops _ (c := j * (m * ((j+1)+1) + 1) + 1) ?_).trans ?_
  · intro y
    simp only [Term.ops,add_zero]
    exact Nat.succ_le_succ (hp y)
  rw [enum_size,Fintype.card_fun,Fintype.card_fin,Fintype.card_fin]

theorem cellOps_mono {D W : ℕ} (hm : m ≤ D) (hq : q ≤ W) :
    cellOps j m q ≤ cellOps j D W :=
  Nat.mul_le_mul (Nat.pow_le_pow_left hq _) (Nat.succ_le_succ (Nat.succ_le_succ
    (Nat.mul_le_mul_left _ (Nat.succ_le_succ (Nat.mul_le_mul_right _ hm)))))

variable [DecidableEq I] [DecidableEq K] {i : I}

/-- A list of pairs before performing any arithmetic. -/
def jobs (L R : Finset I) (l : List K) (i : I) (B : List (Row K n j q)) :=
  (probes n j L R l i).flatMap fun u => B.map fun v => (u,v)

theorem jobs_size (L R : Finset I) (l : List K) (i : I) (B : List (Row K n j q)) :
    (jobs L R l i B).length = (probes n j L R l i).length * B.length := by
  unfold jobs
  induction probes n j L R l i with
  | nil => simp
  | cons x xs ih => rw [List.flatMap_cons,List.length_append,List.length_map,ih,
      List.length_cons,Nat.succ_mul,add_comm]

def candidates (L R : Finset I) (l : List K) (G : Core K (n i) p q)
    (B : List (Row K n j q)) : List (Row K n j p) :=
  (jobs L R l i B).map fun a =>
    (capture (enum (LiftIndex j p)) (entry G a.1 a.2.1),Function.update a.2.2 i (values a.1))

theorem candidates_mem (L R : Finset I) (l : List K) (G : Core K (n i) p q)
    (B : List (Row K n j q)) {x : Row K n j p} :
    x ∈ candidates L R l G B ↔ ∃ a ∈ menu n j L R l.toFinset i, ∃ y ∈ B,
      (shift G a y.1,Function.update y.2 i a) = x := by
  constructor
  · intro hx
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hx
    obtain ⟨u,hu,hz⟩ := List.mem_flatMap.mp hz
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hz
    refine ⟨values u,(probes_spec L R l i _).mpr ⟨u,hu,rfl⟩,v,hv,?_⟩
    rw [capture_spec (fun t => FinEnum.mem_toList t)]
    simp only [entry_eval]
  · rintro ⟨a,ha,y,hy,rfl⟩
    obtain ⟨u,hu,rfl⟩ := (probes_spec L R l i _).mp ha
    refine List.mem_map.mpr ⟨(u,y),List.mem_flatMap.mpr
      ⟨u,hu,List.mem_map.mpr ⟨y,hy,rfl⟩⟩,?_⟩
    rw [capture_spec (fun t => FinEnum.mem_toList t)]
    simp only [entry_eval]

end TTOrder.SweepWork
