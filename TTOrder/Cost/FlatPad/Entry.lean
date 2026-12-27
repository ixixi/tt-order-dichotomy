module

public import TTOrder.Cost.FlatBuild.Lookup
public import TTOrder.Cost.PadTrain
import TTOrder.Cost.Local.Equations

/-! A row-major core after padding. The first and last flags are
independent, so the one-core case uses both boundary conventions. -/

@[expose] public section
namespace TTOrder.FlatPad

open Encoding Train
variable {I K : Type} [Field K] {n : I → ℕ} {i : I} {w : List I} {p q t : ℕ}

def cell (first last : Bool) (g : Flat.Block K) (x a k : ℕ) : K :=
  if decide (x < g.1) then
    if decide (a < g.2.1) && decide (k < g.2.2.1) then Local.coreAt g x a k else 0
  else if (first || decide (a = g.2.1 + (x-g.1))) &&
      (last || decide (k = g.2.2.1 + (x-g.1))) then 1 else 0

def block (t : ℕ) (first last : Bool) (g : Flat.Block K) : Flat.Block K :=
  FlatBuild.make (g.1+t) (if first then 1 else g.2.1+t) (if last then 1 else g.2.2.1+t)
    (cell first last g)

theorem old (C : Train K n w q) (G : Core K (n i) p q) (v : Fin (n i)) (a : Fin p)
    (k : Fin (Pad.width w q t)) (f : Bool) :
    cell f w.isEmpty (Flat.block G) v.val a.val k.val = Pad.oldRow t C (G v a) k := by
  have hm : (Flat.block G).1 = n i := rfl
  have hp : (Flat.block G).2.1 = p := rfl
  have hq : (Flat.block G).2.2.1 = q := rfl
  simp only [cell,hm,hp,hq,decide_eq_true v.isLt,decide_eq_true a.isLt,
    Bool.true_and,ite_true,decide_eq_true_eq]
  cases C with
  | nil =>
    rw [ite_eq_left k.isLt]
    exact (Local.core_value G v a k).trans (by rw [Fin.eq_zero k]; rfl)
  | @cons i w q r H C =>
    obtain ⟨b,rfl⟩ := (finSumFinEquiv (m := q) (n := t)).surjective k
    simp only [Pad.oldRow,Equiv.symm_apply_apply]
    cases b with
    | inl b =>
      rw [finSumFinEquiv_apply_left,Fin.val_castAdd,ite_eq_left b.isLt]
      exact Local.core_value G v a b
    | inr b =>
      rw [finSumFinEquiv_apply_right,Fin.val_natAdd,ite_eq_right (Nat.not_lt.mpr (Nat.le_add_right _ _))]
      rfl

theorem fresh (C : Train K n w q) (G : Core K (n i) p q) (j : Fin t)
    (k : Fin (Pad.width w q t)) (f : Bool) (a : ℕ) (ha : f = true ∨ a = p+j.val) :
    cell f w.isEmpty (Flat.block G) (n i+j.val) a k.val =
      Pad.row C G (finSumFinEquiv (.inr j)) (.inr j) k := by
  have ht : f || decide (a = p+j.val) := by simpa using ha
  have he : (w.isEmpty || decide (k.val = q+j.val)) = true ↔ k = Pad.state w (.inr j) := by
    cases C with
    | nil => exact iff_of_true rfl (Subsingleton.elim _ _)
    | cons H C =>
      simp only [Pad.state,finSumFinEquiv_apply_right,List.isEmpty_cons,Bool.false_or,decide_eq_true_eq]
      exact (Fin.ext_iff (a := k) (b := Fin.natAdd q j)).symm
  simp only [cell,Flat.block,decide_eq_true_eq,Nat.not_lt.mpr (Nat.le_add_right (n i) j.val),
    ite_false,Nat.add_sub_cancel_left,ht,Bool.true_and,he,
    Pad.row,true_and]

theorem first_eq (C : Train K n w q) (G : Core K (n i) 1 q) (x : Fin (n i+t)) (a : Fin 1)
    (k : Fin (Pad.width w q t)) :
    cell true w.isEmpty (Flat.block G) x.val a.val k.val = Pad.row C G x (Pad.initial x) k := by
  obtain ⟨b,rfl⟩ := finSumFinEquiv.surjective x
  simp only [Pad.initial,Equiv.symm_apply_apply]
  cases b with
  | inl v =>
    simp only [Sum.elim_inl,Pad.row,Equiv.symm_apply_apply]
    rw [Fin.eq_zero a,finSumFinEquiv_apply_left,Fin.val_castAdd]
    exact old C G v 0 k true
  | inr j => exact fresh C G j k true a.val (.inl rfl)

theorem later_eq (C : Train K n w q) (G : Core K (n i) p q) (x : Fin (n i+t)) (a : Fin (p+t))
    (k : Fin (Pad.width w q t)) :
    cell false w.isEmpty (Flat.block G) x.val a.val k.val =
      Pad.row C G x (finSumFinEquiv.symm a) k := by
  obtain ⟨b,rfl⟩ := finSumFinEquiv.surjective x
  obtain ⟨u,rfl⟩ := finSumFinEquiv.surjective a
  rw [Equiv.symm_apply_apply]
  cases b with
  | inl v =>
    cases u with
    | inl a =>
      simp only [Pad.row,Equiv.symm_apply_apply,Sum.elim_inl]
      rw [finSumFinEquiv_apply_left,Fin.val_castAdd,finSumFinEquiv_apply_left,Fin.val_castAdd]
      exact old C G v a k false
    | inr r =>
      have h : finSumFinEquiv (Sum.inl v) ≠ (finSumFinEquiv (Sum.inr r) : Fin (n i+t)) :=
        fun e => Sum.inl_ne_inr (finSumFinEquiv.injective e)
      simp only [Pad.row,h,false_and,ite_false]
      simp only [cell,Flat.block,finSumFinEquiv_apply_left,finSumFinEquiv_apply_right,
        Fin.val_castAdd,Fin.val_natAdd,decide_eq_true_eq,v.isLt,Bool.and_eq_true,
        Nat.not_lt.mpr (Nat.le_add_right p r.val),false_and,ite_true,ite_false]
  | inr j =>
    cases u with
    | inl a =>
      have ha : a.val ≠ p+j.val := by omega
      simp only [Pad.row,Equiv.symm_apply_apply,Sum.elim_inr]
      simp only [cell,Flat.block,
        finSumFinEquiv_apply_left,finSumFinEquiv_apply_right,Fin.val_castAdd,Fin.val_natAdd,
        decide_eq_true_eq,Nat.not_lt.mpr (Nat.le_add_right (n i) j.val),Bool.false_eq_true,
        ite_false,Nat.add_sub_cancel_left,decide_eq_false ha,Bool.false_or,Bool.false_and]
      rfl
    | inr r =>
      by_cases he : r = j
      · subst r
        exact fresh C G j k false (p+j.val) (.inr rfl)
      have h : finSumFinEquiv (Sum.inr j) ≠ (finSumFinEquiv (Sum.inr r) : Fin (n i+t)) :=
        fun e => he (Sum.inr.inj (finSumFinEquiv.injective e)).symm
      have hr : p+r.val ≠ p+j.val := by omega
      simp only [Pad.row,h,false_and,ite_false]
      simp only [cell,Flat.block,finSumFinEquiv_apply_right,ite_false,
        Fin.val_natAdd,decide_eq_true_eq,Nat.not_lt.mpr (Nat.le_add_right (n i) j.val),
        Bool.false_eq_true,Nat.add_sub_cancel_left,decide_eq_false hr,Bool.false_or,Bool.false_and]

end TTOrder.FlatPad
