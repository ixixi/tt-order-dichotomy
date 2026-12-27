module

public import TTOrder.Cost.Recover.Coordinates
public import TTOrder.Cost.Point

/-! Materialize the square pivot once per layer. Each candidate
right hand side reads the input train at one point per suffix,
and is reused in all its Cramer quotients. -/

@[expose] public section
namespace TTOrder.Recover
open Encoding

variable {I K Y : Type} [Field K] {n : I → ℕ} {w : List I}
  {p q m r W : ℕ}

def cache [Zero Y] (v : Fin r → Y) : Fin r → Y :=
  store (List.finRange r) 0 v

theorem cache_eq [Zero Y] (v : Fin r → Y) : cache v = v := by
  funext i
  exact store_mem _ _ _ _ (List.mem_finRange i)

def square (M : Matrix (Fin r) (Fin r) K) : Matrix (Fin r) (Fin r) K :=
  Matrix.of (cache fun i => cache fun j => M i j)

theorem square_eq (M : Matrix (Fin r) (Fin r) K) : square M = M := by
  simp only [square,cache_eq]
  rfl

def pointCharge : {w : List I} → {p : ℕ} → Train K n w p → ℕ
  | _,_,.nil => 0
  | _,_,.cons (s := p) (t := q) _ C => pointCharge C + p*(q*2)

omit [Field K] in
theorem point_bound (C : Train K n w p) (hw : ∀ t ≤ w.length, C.bond t ≤ W) :
    pointCharge C ≤ Point.ops w.length W := by
  induction C with
  | nil => simp [pointCharge,Point.ops]
  | @cons i v p q G C ih =>
    have hp : p ≤ W := hw 0 (Nat.zero_le _)
    have hh (a) (h : a ≤ v.length) : C.bond a ≤ W := hw (a+1) (Nat.succ_le_succ h)
    have hq : q ≤ W := by simpa only [Train.bond] using hh 0 (Nat.zero_le _)
    rw [pointCharge,Point.ops,List.length_cons,Nat.succ_mul]
    exact Nat.add_le_add (ih hh) (Nat.mul_le_mul hp (Nat.mul_le_mul_right _ hq))

theorem point_charge (C : Train K n w p) (x : Coord n) : (Point.vec x C).2 = pointCharge C := by
  induction C with
  | nil => rfl
  | cons G C ih => simp only [Point.vec,pointCharge,ih]

def entryFn (C : Train K n w 1) : Tensor K n := fun x => (Point.eval C x).1

theorem entryFn_eq (C : Train K n w 1) : entryFn C = C.eval := funext (Point.eval_eq C)

variable [DecidableEq I] {J : Finset I}

def layer (C : Train K n w 1) (i : I) (a : Fin p → Cells n J) (F : Frame n) :
    Core K (n i) p F.r :=
  let M := square (F.matrix (insert i J) (entryFn C)).transpose
  cache fun v => Matrix.of (cache fun t =>
    let x := cache (rhs F (insert i J) (entryFn C) (addCell i (a t) v))
    cache fun k => (quotient M x k).eval)

theorem layer_eq (C : Train K n w 1) (i : I) (a : Fin p → Cells n J) (F : Frame n)
    (v : Fin (n i)) (t : Fin p) (k : Fin F.r) :
    layer C i a F v t k = coords F (insert i J) C.eval (addCell i (a t) v) k := by
  simp only [layer,cache_eq,square_eq,Matrix.of_apply,entryFn_eq,coords]

def last (C : Train K n w 1) (z : Coord n) (i : I) (a : Fin p → Cells n J) :
    Core K (n i) p 1 :=
  cache fun v => Matrix.of (cache fun t => cache fun _ =>
    entryFn C (fill (insert i J) (addCell i (a t) v) z))

theorem last_eq (C : Train K n w 1) (z : Coord n) (i : I) (a : Fin p → Cells n J)
    (v : Fin (n i)) (t : Fin p) :
    last C z i a v t 0 = C.eval (fill (insert i J) (addCell i (a t) v) z) := by
  simp only [last,cache_eq,Matrix.of_apply,entryFn_eq]

def layerOps (m p r P : ℕ) :=
  r*r*P + m*p*(r*P + r*quotientOps r)

theorem layerOps_mono {D b P Q : ℕ} (hm : m ≤ D) (hp : p ≤ b) (hr : r ≤ b) (h : P ≤ Q) :
    layerOps m p r P ≤ layerOps D b b Q := by
  have hd : detOps r ≤ detOps b := Nat.mul_le_mul (Nat.factorial_le hr)
    (Nat.succ_le_succ (Nat.succ_le_succ hr))
  have hq : quotientOps r ≤ quotientOps b := Nat.succ_le_succ (Nat.add_le_add hd hd)
  exact Nat.add_le_add (Nat.mul_le_mul (Nat.mul_le_mul hr hr) h)
    (Nat.mul_le_mul (Nat.mul_le_mul hm hp)
      (Nat.add_le_add (Nat.mul_le_mul hr h) (Nat.mul_le_mul hr hq)))

end TTOrder.Recover
