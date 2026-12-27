module

public import TTOrder.Cost.Prepare.Represent

/-! At a bond of width p, store one p-vector per selected entry
of the pivot. A transition uses the same physical choice in every
channel. The resulting j²p scalars are stored before the next layer. -/

@[expose] public section
namespace TTOrder.Prepare
open Finset Module Submodule

abbrev Channel (j : ℕ) := Fin j × Fin j
abbrev Slot (j p : ℕ) := Channel j × Fin p
abbrev Vector (K : Type) (j p : ℕ) := Slot j p → K

variable {K I : Type} [Field K] {n : I → ℕ}
  {w : List I} {p q j m : ℕ}

def columns (j p : ℕ) := (List.finRange j ×ˢ List.finRange j) ×ˢ List.finRange p

theorem columns_full (x : Slot j p) : x ∈ columns j p := by obtain ⟨⟨a,b⟩,r⟩ := x; simp [columns]

theorem columns_size (j p : ℕ) : (columns j p).length = Fintype.card (Slot j p) := by
  simp [columns,List.length_product]

def route (G : Fin m → Matrix (Fin p) (Fin q) K) (u : Channel j → Fin m → K) :
    Vector K j q →ₗ[K] Vector K j p where
  toFun v := fun a => ∑ b, (∑ r, u a.1 r * G r a.2 b) * v (a.1,b)
  map_add' v y := by
    funext a
    simp [mul_add,sum_add_distrib]
  map_smul' r v := by
    funext a
    simp [mul_sum,mul_left_comm]

def materialize (v : Vector K j p) := Recover.store (columns j p) (fun _ => 0) v

theorem materialize_eq (v : Vector K j p) : materialize v = v :=
  funext fun i => Recover.store_mem _ _ _ i (columns_full i)

abbrev Channels (K : Type) {I : Type} (n : I → ℕ) (j : ℕ) :=
  ∀ i, Fin (n i) → Channel j → Fin (n i) → K

variable (Z : Channels K n j)

def carry (C : Train K n w p) (x : Coord n) : Vector K j p :=
  fun a => C.weighted (fun i => Z i (x i) a.1) a.2 0

theorem carry_cons {i : I} (G : Fin (n i) → Matrix (Fin p) (Fin q) K)
    (C : Train K n w q) (x : Coord n) :
    carry Z (Train.cons (i := i) G C) x = route G (Z i (x i)) (carry Z C x) := by
  funext a
  simp only [carry,Train.weighted,Matrix.mul_apply,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul]
  rfl

theorem carry_congr (C : Train K n w p) {x y : Coord n} (h : ∀ i ∈ w, x i = y i) :
    carry Z C x = carry Z C y := by
  funext a
  unfold carry
  rw [C.weighted_congr (z := fun i => Z i (x i) a.1)
    (u := fun i => Z i (y i) a.1) (fun i hi => by rw [h i hi])]

def batch {i : I} (G : Fin (n i) → Matrix (Fin p) (Fin q) K) (l : List (Vector K j q)) :=
  ((List.finRange (n i)) ×ˢ l).map fun a => materialize (route G (Z i a.1) a.2)

theorem mem_batch {i : I} (G : Fin (n i) → Matrix (Fin p) (Fin q) K)
    (l : List (Vector K j q)) (u : Vector K j p) :
    u ∈ batch Z (i := i) G l ↔ ∃ a v, v ∈ l ∧ u = route G (Z i a) v := by
  constructor
  · intro hu
    obtain ⟨⟨a,v⟩,hx,rfl⟩ := List.mem_map.mp hu
    exact ⟨a,v,(List.mem_product.mp hx).2,materialize_eq _⟩
  · rintro ⟨a,v,hv,rfl⟩
    exact List.mem_map.mpr ⟨(a,v),List.mem_product.mpr ⟨List.mem_finRange a,hv⟩,materialize_eq _⟩

end TTOrder.Prepare
