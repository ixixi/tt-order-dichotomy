module

public import TTOrder.Cost.SweepWork.Cost

/-! Keep a common denominator through each reduction. The bounds on
partial reductions are valid even for a list with repeated indices. -/

@[expose] public section
namespace TTOrder.SweepWork
open Oracle Encoding Height Elimination

structure Sized (D b : ℕ) (x : ℚ) : Prop where
  pos : 0 < D
  small : D ≤ 2^b
  num : Cleared D b x

namespace Sized
variable {D E b c : ℕ} {x y : ℚ} {X : Type}

theorem unit (h : Cleared 1 b x) : Sized 1 b x := ⟨Nat.one_pos,Nat.one_le_two_pow,h⟩

theorem mul (hx : Sized D b x) (hy : Sized E c y) : Sized (D*E) (b+c) (x*y) :=
  ⟨Nat.mul_pos hx.pos hy.pos,by rw [pow_add]; exact Nat.mul_le_mul hx.small hy.small,
   hx.num.mul hy.num⟩

private theorem ofFn_get_eq (l : List X) (f : X → ℚ) :
    List.ofFn (fun i => f (l.get i)) = l.map f := by
  change List.ofFn (f ∘ l.get) = _
  rw [← List.map_ofFn,List.ofFn_get]

theorem sum {f : X → ℚ} (hD : 0 < D) (h : D ≤ 2^b)
    (hf : ∀ x, Sized D b (f x)) (l : List X) (hl : l.length ≤ 2^c) :
    Sized D (c + b) (l.map f).sum := by
  refine ⟨hD,h.trans (Nat.pow_le_pow_right (by decide) (Nat.le_add_left _ _)),?_⟩
  have ht : Fintype.card (Fin l.length) ≤ 2^c := by rwa [Fintype.card_fin]
  have he := Cleared.sum (fun i : Fin l.length => (hf (l.get i)).num) ht
  rw [← List.sum_ofFn,ofFn_get_eq l f] at he
  exact he

theorem prod {f : X → ℚ} (hD : 0 < D) (h : D ≤ 2^b)
    (hf : ∀ x, Sized D b (f x)) (l : List X) :
    Sized (D^l.length) (b*l.length) (l.map f).prod := by
  refine ⟨Nat.pow_pos hD,by rw [pow_mul]; exact Nat.pow_le_pow_left h _,?_⟩
  have he := Cleared.prod (fun i : Fin l.length => (hf (l.get i)).num)
  rw [Fintype.card_fin,← List.prod_ofFn,ofFn_get_eq l f] at he
  exact he

end Sized

def factorSize (j N : ℕ) := N + ((j+j) + N)

def magnitude (j N : ℕ) :=
  factorSize j N + factorSize j N * j + rowBits j N N + N*j + j*j

def wordLimit (j N : ℕ) := (4*magnitude j N + 11) + mulBits (entryBits j N)

def Fits (j N : ℕ) (x : ℚ) := (rationals.put x).length ≤ wordLimit j N

variable {j N b D : ℕ} {x : ℚ}

theorem Sized.fits (hx : Sized D b x) (h : b ≤ magnitude j N) : Fits j N x := by
  unfold Fits wordLimit
  exact (hx.num.word hx.pos hx.small).trans (by omega)

theorem Fits.cell (h : (rationals.put x).length ≤ entryBits j N) : Fits j N x := by
  unfold Fits wordLimit mulBits divBits
  omega

def points (j : ℕ) : List ℚ := (List.range (j+1)).map Nat.cast

theorem points_grid (j : ℕ) : (points j).toFinset = grid j := by
  rw [points,List.toFinset_map,List.toFinset_range,grid]

variable {I : Type} [DecidableEq I] {n : I → ℕ} {i : I} {L R : Finset I}

theorem probe_value {u : Probe ℚ j (n i)} (hu : u ∈ probes n j L R (points j) i)
    (a b : Fin j) (v : Fin (n i)) : Sized 1 (j+j) (u a b v).eval := by
  have h := (probes_spec (n := n) L R (points j) i (values u)).mpr ⟨u,hu,rfl⟩
  rw [points_grid] at h
  exact Sized.unit (menu_entry h a b v)

theorem probe_safe {u : Probe ℚ j (n i)} (hu : u ∈ probes n j L R (points j) i)
    (a b : Fin j) (v : Fin (n i)) (N : ℕ) : (u a b v).Safe (Fits j N) := by
  have h := (probe_value hu a b v).fits
    (show j+j ≤ magnitude j N by unfold magnitude factorSize; omega)
  unfold probes at hu
  split at hu
  · obtain ⟨r,_,rfl⟩ := List.mem_map.mp hu
    exact h
  split at hu
  · obtain ⟨r,_,rfl⟩ := List.mem_map.mp hu
    exact h
  obtain ⟨a,_,rfl⟩ := List.mem_map.mp hu
  let r := labelAt (points j) a
  have ht (t) : Sized 1 j (labelValue r v t) := by
    apply Sized.unit
    unfold labelValue
    cases r t with
    | none => exact Cleared.zero _ _
    | some z =>
      dsimp only
      split
      · apply on_grid
        rw [← points_grid]
        exact z.2.property
      exact Cleared.zero _ _
  apply Term.sum_safe
  · exact fun t => (ht t).fits (by unfold magnitude factorSize; omega)
  intro s hs
  rw [enum_size,Fintype.card_fin] at hs
  exact (Sized.sum Nat.one_pos Nat.one_le_two_pow ht s
    (hs.trans Nat.lt_two_pow_self.le)).fits (by unfold magnitude factorSize; omega)

end TTOrder.SweepWork
