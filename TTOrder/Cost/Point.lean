module

public import TTOrder.Cost.SweepWork.Dense

/-! Point evaluation forms one vector per suffix. All entries of the
vector are stored before the next matrix is applied. -/

@[expose] public section
namespace TTOrder.Point
open SweepWork Encoding
variable {K I : Type} [Field K] {n : I → ℕ} {w : List I} {m p q W : ℕ}

def cell (G : Core K m p q) (a : Fin m) (v : Fin q → K) (r : Fin p) : Term K :=
  Term.sum (List.finRange q) fun y => .mul (.val (G a r y)) (.val (v y))

def vec (x : Coord n) : {w : List I} → {p : ℕ} → Train K n w p → (Fin p → K) × ℕ
  | _,_,.nil => (fun _ => 1,0)
  | _,_,.cons (i := i) (s := s) (t := t) G C =>
    let v := vec x C
    (capture (List.finRange s) (cell G (x i) v.1), v.2 + s*(t*2))

def eval (C : Train K n w 1) (x : Coord n) : K × ℕ :=
  let v := vec x C
  (v.1 0,v.2)

def ops (d W : ℕ) := d * (W * (W*2))

theorem cell_ops (G : Core K m p q) (a : Fin m) (v : Fin q → K) (r : Fin p) :
    (cell G a v r).ops ≤ q*2 := by
  unfold cell
  refine le_trans ?_ (congrArg (fun l => l*2) (List.length_finRange (n := q))).le
  apply Term.sum_ops (c := 1)
  intro y
  exact le_rfl

theorem vec_eq (C : Train K n w p) (x : Coord n) (r : Fin p) :
    (vec x C).1 r = C.run x r 0 := by
  induction C with
  | nil => simp [vec,Train.run,Matrix.one_apply,Subsingleton.elim r 0]
  | @cons i v s t G C ih =>
    rw [vec]
    dsimp only
    rw [capture_spec (fun _ => List.mem_finRange _)]
    dsimp only
    rw [cell,Term.eval_sum,
      ← List.sum_toFinset _ (List.nodup_finRange _),List.toFinset_finRange]
    simp only [Train.run,Matrix.mul_apply,Term.eval,ih]

theorem eval_eq (C : Train K n w 1) (x : Coord n) : (eval C x).1 = C.eval x :=
  vec_eq C x 0

theorem vec_cost (C : Train K n w p) (hw : ∀ t ≤ w.length, C.bond t ≤ W) (x : Coord n) :
    (vec x C).2 ≤ ops w.length W := by
  induction C with
  | nil => simp [vec,ops]
  | @cons i v p q G C ih =>
    have hp : p ≤ W := hw 0 (Nat.zero_le _)
    have hh (a : ℕ) (h : a ≤ v.length) : C.bond a ≤ W := hw (a+1) (Nat.succ_le_succ h)
    have hq : q ≤ W := by simpa only [Train.bond] using hh 0 (Nat.zero_le _)
    rw [vec,ops,List.length_cons,Nat.succ_mul]
    exact Nat.add_le_add (ih hh) (Nat.mul_le_mul hp (Nat.mul_le_mul_right _ hq))

theorem eval_cost (C : Train K n w 1) (hw : ∀ t ≤ w.length, C.bond t ≤ W) (x : Coord n) :
    (eval C x).2 ≤ ops w.length W := vec_cost C hw x

end TTOrder.Point
