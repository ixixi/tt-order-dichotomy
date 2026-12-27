module

public import TTOrder.Cost.FlatPad.Entry
import TTOrder.Cost.Padding

/-! Realize Train.pad on the actual lists of coefficients and
transport each order on the same physical axes. No condition on the
original entries or on the existence of internal bonds is needed. -/

@[expose] public section
namespace TTOrder.FlatPad

open Encoding Train
variable {I K : Type} [Field K] {n : I → ℕ} {w : List I} {p : ℕ}

def run (t : ℕ) (first : Bool) (u : Flat.Data K) : Flat.Data K :=
  (List.range u.length).map fun s =>
    block t (first && decide (s = 0)) (decide (s+1 = u.length)) (u.getD s default)

theorem run_cons (t : ℕ) (first : Bool) (g : Flat.Block K) (u : Flat.Data K) :
    run t first (g::u) = block t first u.isEmpty g :: run t false u := by
  have he : decide (0 = u.length) = u.isEmpty := by cases u <;> simp
  simp only [run,List.length_cons,List.range_succ_eq_map,List.map_cons,List.map_map,
    decide_true,Bool.and_true,List.getD_cons_zero,he,Function.comp_def,
    Nat.succ_ne_zero,decide_false,Bool.and_false,Bool.false_and,List.getD_cons_succ,
    Nat.succ_inj]

theorem suffix_eq (t : ℕ) (C : Train K n w p) :
    run t false (Flat.data C) = Flat.data (Pad.suffix t C) := by
  induction C with
  | nil => rfl
  | @cons i w p q G C ih =>
    rw [Flat.data,run_cons,Pad.suffix,Flat.data,ih]
    congr 1
    cases C with
    | nil =>
      apply FlatBuild.make_eq
      intro x a k
      exact later_eq .nil G x a k
    | cons H C =>
      apply FlatBuild.make_eq
      intro x a k
      exact later_eq (.cons H C) G x a k

theorem run_eq (t : ℕ) (C : Train K n w 1) :
    run t true (Flat.data C) = Flat.data (C.pad t) := by
  cases C with
  | nil => rfl
  | cons G C =>
    rw [Flat.data,run_cons,Train.pad,Flat.data,suffix_eq]
    congr 1
    cases C with
    | nil =>
      apply FlatBuild.make_eq
      intro x a k
      exact first_eq .nil G x a k
    | cons H C =>
      apply FlatBuild.make_eq
      intro x a k
      exact first_eq (.cons H C) G x a k

def input (t : ℕ) (X : Input K) : Input K where
  d := X.d
  n i := X.n i+t
  train := X.train.pad t
  nonempty := X.nonempty
  positive i := Nat.add_pos_left (X.positive i) _
  bonds k hk := by
    have hp := X.bonds k hk
    rw [bond_pad]
    split <;> omega

theorem write_eq (c : Code K) (t : ℕ) (X : Input K) :
    Flat.write c (run t true (Flat.data X.train)) = Input.write c (input t X) := by
  rw [run_eq,Flat.write_data]
  rfl

theorem eval_eq (t : ℕ) (X : Input K) : (input t X).eval = TTOrder.pad X.eval t :=
  X.train.eval_pad t (List.ne_nil_of_length_pos (by simpa using X.nonempty)) (List.toFinset_finRange _)

theorem fits (t b : ℕ) (X : Input K) (v : List (Fin X.d)) :
    Fits (input t X).eval (b+t) v ↔ Fits X.eval b v := by
  rw [eval_eq]
  exact fits_pad X.eval t b v

theorem hasOrder (t b : ℕ) (X : Input K) :
    HasOrder (input t X).eval (b+t) ↔ HasOrder X.eval b :=
  exists_congr (fits t b X)

end TTOrder.FlatPad
