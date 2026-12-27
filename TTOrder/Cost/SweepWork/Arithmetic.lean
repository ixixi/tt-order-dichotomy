module

public import TTOrder.Cost.Elimination
public import Mathlib.Data.FinEnum

/-! A dense arithmetic schedule. Each reduction starts at its neutral
element. Arithmetic is charged at every internal node, with no sharing
between cells. A property of all values includes the inputs and every
partial sum and product. -/

@[expose] public section
namespace TTOrder.SweepWork

inductive Term (K : Type) where
  | val (x : K)
  | add (x y : Term K)
  | mul (x y : Term K)
  | sub (x y : Term K)
  | div (x y : Term K)

namespace Term
variable {K X : Type} [Field K]

def eval : Term K → K
  | val x => x
  | add x y => x.eval + y.eval
  | mul x y => x.eval * y.eval
  | sub x y => x.eval - y.eval
  | div x y => x.eval / y.eval

def ops : Term K → ℕ
  | val _ => 0
  | add x y | mul x y | sub x y | div x y => x.ops + y.ops + 1

def Safe (P : K → Prop) : Term K → Prop
  | val x => P x
  | add x y => P (x.eval + y.eval) ∧ Safe P x ∧ Safe P y
  | mul x y => P (x.eval * y.eval) ∧ Safe P x ∧ Safe P y
  | sub x y => P (x.eval - y.eval) ∧ Safe P x ∧ Safe P y
  | div x y => P (x.eval / y.eval) ∧ Safe P x ∧ Safe P y

def sum (l : List X) (f : X → Term K) : Term K :=
  l.foldr (fun i t => add (f i) t) (val 0)

def prod (l : List X) (f : X → Term K) : Term K :=
  l.foldr (fun i t => mul (f i) t) (val 1)

theorem eval_sum (l : List X) (f : X → Term K) :
    (sum l f).eval = (l.map fun i => (f i).eval).sum := by
  induction l with
  | nil => simp [sum,eval]
  | cons x l ih => simp only [sum,List.foldr_cons] at *; simp [eval,ih]

theorem eval_prod (l : List X) (f : X → Term K) :
    (prod l f).eval = (l.map fun i => (f i).eval).prod := by
  induction l with
  | nil => simp [prod,eval]
  | cons x l ih => simp only [prod,List.foldr_cons] at *; simp [eval,ih]

theorem sum_ops (l : List X) {f : X → Term K} {c : ℕ} (h : ∀ x, (f x).ops ≤ c) :
    (sum l f).ops ≤ l.length * (c+1) := by
  induction l with
  | nil => simp [sum,ops]
  | cons x l ih =>
    simp only [sum,List.foldr_cons,ops,List.length_cons,Nat.succ_mul l.length] at *
    have := h x
    omega

theorem prod_ops (l : List X) {f : X → Term K} {c : ℕ} (h : ∀ x, (f x).ops ≤ c) :
    (prod l f).ops ≤ l.length * (c+1) := by
  induction l with
  | nil => simp [prod,ops]
  | cons x l ih =>
    simp only [prod,List.foldr_cons,ops,List.length_cons,Nat.succ_mul l.length] at *
    have := h x
    omega

theorem sum_safe (l : List X) {f : X → Term K} {P : K → Prop}
    (h : ∀ x, (f x).Safe P)
    (hs : ∀ a : List X, a.length ≤ l.length → P ((a.map fun i => (f i).eval).sum)) :
    (sum l f).Safe P := by
  induction l with
  | nil => simpa [sum,Safe] using hs [] le_rfl
  | cons x l ih =>
    have he := hs (x::l) le_rfl
    rw [← eval_sum] at he
    exact ⟨he,h x,ih fun a ha => hs a (ha.trans (Nat.le_succ _))⟩

theorem prod_safe (l : List X) {f : X → Term K} {P : K → Prop}
    (h : ∀ x, (f x).Safe P)
    (hs : ∀ a : List X, a.length ≤ l.length → P ((a.map fun i => (f i).eval).prod)) :
    (prod l f).Safe P := by
  induction l with
  | nil => simpa [prod,Safe] using hs [] le_rfl
  | cons x l ih =>
    have he := hs (x::l) le_rfl
    rw [← eval_prod] at he
    exact ⟨he,h x,ih fun a ha => hs a (ha.trans (Nat.le_succ _))⟩

end Term
end TTOrder.SweepWork
