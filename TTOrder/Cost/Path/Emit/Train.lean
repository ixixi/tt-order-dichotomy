module

public import TTOrder.Cost.Path.Run
public import TTOrder.Cost.Deterministic
public import TTOrder.Cost.Encoding.Train

/-! Compile a word of partial transitions on six states to a binary
train. Initial and final states are both zero. Its endpoint bonds
have dimension one and every internal bond has dimension six. -/

@[expose] public section
namespace TTOrder.Path

variable {I : Instance} (K : Type) [Field K]

def axes (w : Word I) : List (Axis I) := w.map Prod.fst

namespace Emit

def layer {p q : ℕ} (inState : Fin p → Q) (outState : Fin q → Q)
    (f : Token) : Encoding.Core K 2 p q :=
  fun v => Matrix.of fun i j => if f v (inState i) = some (outState j) then 1 else 0

def left (f : Token) : Encoding.Core K 2 1 6 := layer K (fun _ => 0) id f
def mid (f : Token) : Encoding.Core K 2 6 6 := layer K id id f
def right (g : Token) : Encoding.Core K 2 6 1 := layer K id (fun _ => 0) g

def tail (b : Axis I) (g : Token) :
    (u : Word I) → Train K (fun _ : Axis I => 2) (axes u ++ [b]) 6
  | [] => .cons (right K g) .nil
  | (i,f) :: u => .cons (i := i) (mid K f) (tail b g u)

theorem row {p q : ℕ} (r : Fin p → Q) (s : Fin q → Q) (hs : Function.Injective s)
    (f : Token) (v : Bit) (i : Fin p) : Train.PartialRow (layer K r s f v i) := by
  constructor
  · intro j
    simp only [layer,Matrix.of_apply]
    split <;> simp
  · intro j k hj hk
    simp [layer] at hj hk
    exact hs (Option.some.inj (hj.symm.trans hk))

theorem tail_deterministic (b : Axis I) (g : Token) (u : Word I) :
    (tail K b g u).Deterministic := by
  induction u with
  | nil =>
    exact ⟨fun v i => row K _ _ (fun _ _ _ => Subsingleton.elim ..) g v i,trivial⟩
  | cons a u ih =>
    obtain ⟨i,f⟩ := a
    exact ⟨fun v j => row K _ _ Function.injective_id f v j,ih⟩

theorem tail_bond (b : Axis I) (g : Token) (u : Word I) (k : ℕ) :
    (tail K b g u).bond k = if k ≤ u.length then 6 else 1 := by
  induction u generalizing k with
  | nil => rcases k with _|(_|k) <;> simp [tail,Train.bond]
  | cons a u ih =>
    obtain ⟨i,f⟩ := a
    cases k with
    | zero => rfl
    | succ k => exact (ih k).trans (by simp)

theorem step {p : ℕ} (r : Fin p → Q) (f : Token) (i : Axis I)
    {v : List (Axis I)} (C : Train K (fun _ : Axis I => 2) v 6) (x : Bits I) (j : Fin p) :
    (Train.cons (i := i) (layer K r id f) C).run x j 0 =
      (f (x i) (r j)).elim 0 (fun s => C.run x s 0) := by
  rw [Train.run,Matrix.mul_apply]
  cases he : f (x i) (r j) with
  | none => simp [layer,he]
  | some s => simp [layer,he,ite_mul]

theorem tail_eval (b : Axis I) (g : Token) (u : Word I) (x : Bits I) (j : Q) :
    (tail K b g u).run x j 0 =
      if run x (u ++ [(b,g)]) (some j) = some 0 then 1 else 0 := by
  induction u generalizing j with
  | nil =>
    erw [tail,Train.run,Train.run,Matrix.mul_one]
    simp [right,layer,run]
  | cons a u ih =>
    obtain ⟨i,f⟩ := a
    erw [tail,mid,step,List.cons_append,run_cons]
    cases he : f (x i) j <;> simp [he]
    exact ih _

end Emit

def emit (a : Axis I) (f : Token) (u : Word I) (b : Axis I) (g : Token) :
    Train K (fun _ : Axis I => 2) (a :: (axes u ++ [b])) 1 :=
  .cons (Emit.left K f) (Emit.tail K b g u)

theorem emit_eval (a : Axis I) (f : Token) (u : Word I) (b : Axis I) (g : Token)
    (x : Bits I) :
    (emit K a f u b g).eval x =
      if run x ((a,f) :: (u ++ [(b,g)])) (some 0) = some 0 then 1 else 0 := by
  erw [Train.eval,emit,Emit.left,Emit.step,run_cons]
  cases he : f (x a) 0 <;> simp [he,Emit.tail_eval]

theorem emit_deterministic (a : Axis I) (f : Token) (u : Word I) (b : Axis I) (g : Token) :
    (emit K a f u b g).Deterministic :=
  ⟨fun v j => Emit.row K _ _ Function.injective_id f v j,Emit.tail_deterministic K b g u⟩

theorem emit_bond (a : Axis I) (f : Token) (u : Word I) (b : Axis I) (g : Token) (k : ℕ) :
    (emit K a f u b g).bond k = if 0 < k ∧ k < u.length+2 then 6 else 1 := by
  cases k with
  | zero => rfl
  | succ k =>
    rw [emit,Train.bond,Emit.tail_bond]
    split_ifs <;> omega

theorem emit_bounded (a : Axis I) (f : Token) (u : Word I) (b : Axis I) (g : Token) :
    (emit K a f u b g).Bounded 6 := by
  intro k _
  rw [emit_bond]
  split <;> decide

theorem emit_padded (a : Axis I) (f : Token) (u : Word I) (b : Axis I) (g : Token) (t : ℕ) :
    let C := (emit K a f u b g).pad t
    C.Deterministic ∧ C.Bounded (6+t) ∧
      ∀ k, C.bond k = if 0 < k ∧ k < u.length+2 then 6+t else 1 := by
  refine ⟨(emit_deterministic K a f u b g).pad t,
    Train.bounded_pad _ (emit_bounded K a f u b g) _,fun k => ?_⟩
  rw [Train.bond_pad,emit_bond]
  simp [axes]
  split_ifs <;> omega

end TTOrder.Path
