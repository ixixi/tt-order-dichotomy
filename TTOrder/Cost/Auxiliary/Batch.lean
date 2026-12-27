module

public import TTOrder.Upper.Auxiliary.Coordinates
public import TTOrder.Cost.Oracle.Contract
public import TTOrder.Cost.Encoding.Bounds

/-! Batched contraction of an input train. A channel name and a
source state form one internal state. The final two cores read
the row and column of a channel's three by three coefficient. -/

@[expose] public section
namespace TTOrder.Auxiliary.Batch

variable {I K : Type} [Field K] {n : I → ℕ} {m p q W D : ℕ} {w : List I}

abbrev Weights (K : Type) (n : I → ℕ) (m : ℕ) :=
  Fin m → ∀ i, Fin (n i+1) → Fin (n i) → K

def word (w : List I) : List (Axis I) := w.map axis ++ [none, some none]

theorem length (w : List I) : (word w).length = w.length + 2 := by simp [word]

theorem ordered (hn : w.Nodup) : (word w).Nodup := by
  rw [word,List.nodup_append]
  refine ⟨hn.map axis_injective,by simp,?_⟩
  intro a ha b hb
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp ha
  simp [axis] at hb ⊢
  rcases hb with rfl|rfl <;> simp

theorem full [DecidableEq I] [Fintype I] (ha : w.toFinset = Finset.univ) :
    (word w).toFinset = Finset.univ := by
  ext a
  rcases a with _ | (_ | i)
  · simp [word]
  · simp [word]
  have hi : i ∈ w := List.mem_toFinset.mp (by simp [ha])
  exact iff_of_true (List.mem_toFinset.mpr
    (List.mem_append_left _ (List.mem_map.mpr ⟨i,hi,rfl⟩))) (Finset.mem_univ _)

def cov (z : Weights K n m) (x : Coord (size n)) (a : Fin m) : Covectors K n :=
  fun i => z a i (x (axis i))

/-- All off-diagonal channel blocks are zero. -/
def layer (z : Weights K n m) (i : I) (G : Encoding.Core K (n i) p q) :
    Encoding.Core K (n i+1) (m*p) (m*q) :=
  fun v => Matrix.of fun r s =>
    let a := finProdFinEquiv.symm r
    let b := finProdFinEquiv.symm s
    if a.1 = b.1 then (∑ j, z a.1 i v j • G j) a.2 b.2 else 0

def tail (z : Weights K n m) (f : Fin m → Mat K) :
    {w : List I} → {p : ℕ} → Train K n w p → Train K (size n) (word w) (m*p)
  | _,_,.nil =>
    .cons (t := 3) (i := none) (fun u => Matrix.of fun r v => f (finProdFinEquiv.symm r).1 u v)
      (.cons (i := some none) (fun (v : Fin 3) => Matrix.of fun (j : Fin 3) _ => if j = v then 1 else 0) .nil)
  | _,_,.cons (i := i) G C => .cons (i := axis i) (layer z i G) (tail z f C)

theorem tail_run (z : Weights K n m) (f : Fin m → Mat K) (C : Train K n w p)
    (x : Coord (size n)) (a : Fin m) (b : Fin p) :
    (tail z f C).run x (finProdFinEquiv (a,b)) 0 =
      C.weighted (cov z x a) b 0 * f a (x none) (x (some none)) := by
  induction C with
  | nil =>
    erw [Fin.eq_zero b,tail,Train.run,Train.run,Train.run,Matrix.mul_one,
      Matrix.mul_apply,Train.weighted]
    simp only [Matrix.of_apply,Equiv.symm_apply_apply,Matrix.one_apply,ite_true,one_mul]
    rw [Finset.sum_eq_single (show Fin 3 from x (some none))]
    · rw [ite_eq_left rfl,mul_one]
    · intro c _ hc
      rw [ite_eq_right hc,mul_zero]
    · exact fun h => (h (Finset.mem_univ _)).elim
  | @cons i v r s G C ih =>
    erw [tail,Train.run,Matrix.mul_apply,← finProdFinEquiv.sum_comp,
      Fintype.sum_prod_type,Train.weighted,Matrix.mul_apply,Finset.sum_mul]
    rw [Finset.sum_eq_single a]
    · apply Finset.sum_congr rfl
      intro c _
      simp only [layer,Matrix.of_apply,Equiv.symm_apply_apply,ite_true,cov,mul_assoc]
      exact congrArg (_ * ·) (ih c)
    · intro j _ hj
      simp only [layer,Matrix.of_apply,Equiv.symm_apply_apply,ite_eq_right hj.symm,zero_mul,Finset.sum_const_zero]
    · simp

/-- Fuse a left row of ones with the first core. -/
def close {u : List (Axis I)} (C : Train K (size n) u p) (h : u ≠ []) :
    Train K (size n) u 1 :=
  match C with
  | .nil => (h rfl).elim
  | .cons G C => .cons (fun v => (Matrix.of (fun _ _ => 1) : Matrix (Fin 1) (Fin p) K) * G v) C

theorem close_run {u : List (Axis I)} (C : Train K (size n) u p) (h : u ≠ [])
    (x : Coord (size n)) : (close C h).eval x = ∑ i, C.run x i 0 := by
  cases C with
  | nil => contradiction
  | cons G C =>
    rw [Train.eval,close,Train.run,Matrix.mul_assoc,Matrix.mul_apply]
    simp [Train.run]

def build (z : Weights K n m) (f : Fin m → Mat K) (C : Train K n w 1) :
    Train K (size n) (word w) 1 :=
  close (tail z f C) (by simp [word])

theorem build_eval (z : Weights K n m) (f : Fin m → Mat K) (C : Train K n w 1)
    (x : Coord (size n)) :
    (build z f C).eval x = ∑ a, C.weighted (cov z x a) 0 0 * f a (x none) (x (some none)) := by
  rw [build,close_run,← finProdFinEquiv.sum_comp,Fintype.sum_prod_type]
  simp [tail_run]


theorem dims (h : ∀ i ∈ w, n i ≤ D) : ∀ i ∈ word w, size n i ≤ max 3 (D+1) := by
  rintro (_|(_|i)) hi
  · exact le_max_left _ _
  · exact le_max_left _ _
  have h' : i ∈ w := by simpa [word,axis] using hi
  exact (Nat.succ_le_succ (h i h')).trans (le_max_right _ _)

theorem tail_bonds (z : Weights K n m) (f : Fin m → Mat K) (C : Train K n w p)
    (hm : 0 < m) (h : ∀ t ≤ w.length, 0 < C.bond t ∧ C.bond t ≤ W) :
    ∀ t ≤ (word w).length,
      0 < (tail z f C).bond t ∧ (tail z f C).bond t ≤ max 3 (m*W) := by
  induction C with
  | nil =>
    have hw := (h 0 (by simp)).2
    change 1 ≤ W at hw
    rintro (_|(_|t)) ht
    · exact ⟨Nat.mul_pos hm Nat.one_pos,(Nat.mul_le_mul_left _ hw).trans (le_max_right _ _)⟩
    · exact ⟨show (0:ℕ) < 3 by decide,le_max_left _ _⟩
    · have ht0 : t = 0 := by simp [length] at ht; omega
      subst t
      change 0 < 1 ∧ 1 ≤ max 3 (m*W)
      omega
  | @cons i v r s G C ih =>
    rintro (_|t) ht
    · have h0 := h 0 (by simp)
      exact ⟨Nat.mul_pos hm h0.1,(Nat.mul_le_mul_left _ h0.2).trans (le_max_right _ _)⟩
    exact ih (fun t ht => h (t+1) (Nat.succ_le_succ ht)) t (Nat.succ_le_succ_iff.mp ht)

theorem close_bond {u : List (Axis I)} (C : Train K (size n) u p)
    (h : u ≠ []) (t : ℕ) : (close C h).bond (t+1) = C.bond (t+1) := by
  cases C with
  | nil => contradiction
  | cons => rfl

theorem bounded (z : Weights K n m) (f : Fin m → Mat K) (C : Train K n w 1)
    (hm : 0 < m) (h : C.Bounded W) :
    (build z f C).Bounded (max 3 (m*W)) := by
  rintro (_|t) ht
  · rw [Train.bond]; omega
  rw [build,close_bond]
  exact tail_bonds z f C hm h _ ht

/-- In terms of the number of supplied scalars the estimate is linear
for fixed m, even when physical dimensions or bonds vary. -/
theorem tail_slots (z : Weights K n m) (f : Fin m → Mat K) (C : Train K n w p)
    (hn : ∀ i ∈ w, 0 < n i) :
    (Encoding.coefficients (tail z f C)).length ≤
      2 * m^2 * (Encoding.coefficients C).length + (9*m + 9) := by
  induction C with
  | nil =>
    erw [tail,Encoding.coefficients,List.length_append,Encoding.entries_length,
      Encoding.coefficients,List.length_append,Encoding.entries_length]
    change 3 * (m*1)*3 + (3*3*1 + 0) ≤ 2*m^2*0 + _
    omega
  | @cons i v r s G C ih =>
    rw [show Encoding.coefficients (.cons (i := i) G C) = Encoding.entries G ++ Encoding.coefficients C from rfl]
    erw [tail,Encoding.coefficients,List.length_append,Encoding.entries_length,
      List.length_append,Encoding.entries_length,
      Nat.mul_add,add_assoc]
    refine Nat.add_le_add ?_ (ih (fun i hi => hn i (List.mem_cons_of_mem _ hi)))
    change (n i + 1) * (m*r) * (m*s) ≤ _
    have hi := hn i List.mem_cons_self
    calc
      _ ≤ (2*n i) * (m*r) * (m*s) := by gcongr; omega
      _ = _ := by ring

theorem slots (z : Weights K n m) (f : Fin m → Mat K) (C : Train K n w 1)
    (hm : 0 < m) (hn : ∀ i ∈ w, 0 < n i) :
    (Encoding.coefficients (build z f C)).length ≤
      2 * m^2 * (Encoding.coefficients C).length + (9*m + 9) := by
  refine le_trans ?_ (tail_slots z f C hn)
  suffices aux : ∀ {u : List (Axis I)} {p : ℕ} (D : Train K (size n) u p) (h : u ≠ []), 0 < p →
      (Encoding.coefficients (close D h)).length ≤ (Encoding.coefficients D).length from
    aux _ _ (Nat.mul_pos hm Nat.one_pos)
  intro u p D h hp
  cases D with
  | nil => contradiction
  | cons G C =>
    rw [close,Encoding.coefficients,Encoding.coefficients,List.length_append,
      List.length_append,Encoding.entries_length,Encoding.entries_length]
    exact Nat.add_le_add_right (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega))) _

end TTOrder.Auxiliary.Batch
