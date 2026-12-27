module

public import TTOrder.Cost.FlatBuild.Lookup
public import TTOrder.Upper.Restricted
import TTOrder.Cost.Local.Equations

/-! Right-to-left contraction. Until the first retained axis the
accumulator holds a column, represented by a single physical slice.
After that it holds the output suffix. Each step changes only the
leading block or prepends one new block. -/

@[expose] public section
namespace TTOrder.FlatFactor

open Encoding
abbrev Layer (K : Type) := Flat.Block K × ℕ × Bool
abbrev State (K : Type) := Bool × Flat.Data K
abbrev Check (K : Type) := Flat.Block K → Bool

variable {K I : Type} [Field K] {m d p q r : ℕ} {n : I → ℕ} {w : List I}

def marked (u : Flat.Data K) (x J : List ℕ) : List (Layer K) :=
  u.zip (x.zip ((List.range u.length).map fun i => decide (i ∈ J)))

def cell (g h : Flat.Block K) (a b i j : ℕ) : K :=
  ((List.range g.2.2.1).map fun k => Local.coreAt g a i k * Local.coreAt h b k j).sum

def product (g h : Flat.Block K) (z : ℕ) (keep : Bool) : Flat.Block K :=
  FlatBuild.make (if keep then g.1 else h.1) g.2.1 h.2.2.1 fun x =>
    cell g h (if keep then x else z) (if keep then 0 else x)

def push (ok : Check K) (g : Flat.Block K) (u : Flat.Data K) :=
  if ok g then g :: u else u

def step (ok : Check K) (t : Layer K) (s : State K) : State K :=
  let keep := t.2.2
  (keep || s.1, if keep && s.1 then push ok t.1 s.2
    else push ok (product t.1 (s.2.getD 0 default) t.2.1 keep) s.2.tail)

def column (v : Matrix (Fin p) (Fin 1) K) : Core K 1 p 1 := fun _ => v

def start (K : Type) [Field K] : State K :=
  (false,[Flat.block (column (p := 1) (K := K) 1)])

def sweep (ok : Check K) (l : List (Layer K)) := l.foldr (step ok) (start K)

def run (ok : Check K) (u : Flat.Data K) (x J : List ℕ) : Flat.Data K :=
  (sweep ok (marked u x J)).2

theorem cell_eq (G : Core K m p q) (H : Core K d q r)
    (a : Fin m) (b : Fin d) (i : Fin p) (j : Fin r) :
    cell (Flat.block G) (Flat.block H) a.val b.val i.val j.val = (G a * H b) i j := by
  rw [cell,show (Flat.block G).2.2.1 = q from rfl,Local.sum_range,Matrix.mul_apply]
  simp only [Local.core_value]

theorem fixed (G : Core K m p q) (H : Core K d q r) (a : Fin m) :
    product (Flat.block G) (Flat.block H) a.val false = Flat.block
      (show Core K d p r from fun x => G a * H x) := by
  exact FlatBuild.make_eq _ _ fun x i j => cell_eq G H a x i j

theorem free (G : Core K m p q) (v : Matrix (Fin q) (Fin 1) K) (z : ℕ) :
    product (Flat.block G) (Flat.block (column v)) z true = Flat.block
      (show Core K m p 1 from fun x => G x * v) := by
  exact FlatBuild.make_eq _ _ fun x i j => cell_eq G (column v) x 0 i j

variable [DecidableEq I]

def track (a : Coord n) (C : Finset I) :
    {w : List I} → {p : ℕ} → Train K n w p → List (Layer K)
  | _,_,.nil => []
  | _,_,.cons (i := i) G U => (Flat.block G,(a i).val,decide (i ∈ C)) :: track a C U

omit [Field K] in
theorem track_eq (a : Coord n) (C : Finset I) (U : Train K n w p) :
    track a C U = (Flat.data U).zip
      ((w.map fun i => (a i).val).zip (w.map fun i => decide (i ∈ C))) := by
  induction U <;> simp_all only [track,Flat.data,List.map_cons,List.zip_cons_cons]; rfl

omit [Field K] in
theorem marked_eq (X : Input K) (a : Coord X.n) (C : Finset (Fin X.d))
    {J : List ℕ} (hj : ∀ i : Fin X.d, i.val ∈ J ↔ i ∈ C) :
    marked (Flat.data X.train) ((List.finRange X.d).map fun i => (a i).val) J =
      track a C X.train := by
  simp only [marked,Flat.length,List.length_finRange,← Fixed.range_pos,List.map_map,
    Function.comp_def,hj,track_eq]

end TTOrder.FlatFactor
