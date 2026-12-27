module

public import TTOrder.Cost.Flat.Basic
public import TTOrder.Upper.Small
public import Mathlib.FieldTheory.Finite.Extension

/-! A six-element grid and entrywise extension of a train. The choice
of field is fixed before any input is read. -/

@[expose] public section
namespace TTOrder.Six
open Encoding

variable {I K L : Type} [Field K] [Field L] {n : I → ℕ}
  {p : ℕ} {w : List I}

def lift (φ : K →+* L) : {w : List I} → {p : ℕ} → Train K n w p → Train L n w p
  | _,_,.nil => .nil
  | _,_,.cons G C => .cons (fun x => (G x).map φ) (lift φ C)

def mapBlock (φ : K →+* L) (g : Flat.Block K) : Flat.Block L :=
  (g.1,g.2.1,g.2.2.1,g.2.2.2.map φ)

theorem lift_data (φ : K →+* L) (C : Train K n w p) :
    Flat.data (lift φ C) = (Flat.data C).map (mapBlock φ) := by
  induction C with
  | nil => rfl
  | cons G C ih =>
    simp only [Flat.data,lift,List.map_cons,ih,mapBlock,Flat.block,entries,List.map_ofFn]
    rfl

theorem run (φ : K →+* L) (C : Train K n w p) (x : Coord n) :
    (lift φ C).run x = (C.run x).map φ := by
  induction C with
  | nil =>
    ext a b
    simp [lift,Train.run,Matrix.one_apply,apply_ite φ]
  | cons G C ih =>
    rw [lift,Train.run,ih,Train.run,Matrix.map_mul]

theorem eval (φ : K →+* L) (C : Train K n w 1) :
    (lift φ C).eval = fun x => φ (C.eval x) := by
  funext x
  rw [Train.eval,run]
  rfl

theorem bonds (φ : K →+* L) (C : Train K n w p) (t : ℕ) :
    (lift φ C).bond t = C.bond t := by
  induction C generalizing t with
  | nil => cases t <;> rfl
  | cons G C ih =>
    cases t with
    | zero => rfl
    | succ t => exact ih t

theorem order [Fintype I] [DecidableEq I] (φ : K →+* L)
    (C : Train K n w 1) (v : List I) (b : ℕ) :
    Fits (lift φ C).eval b v ↔ Fits C.eval b v := by
  rw [eval]
  exact fits_map _ _ _ _

theorem finite_grid (K : Type) [Field K] [Finite K] :
    ∃ (L : Type) (_ : Field L) (_ : Finite L) (_ : K →+* L) (_ : DecidableEq L) (l : List L),
      l.length = 6 ∧ 5 < l.toFinset.card ∧ Nat.card L = Nat.card K ^ 3 := by
  classical
  obtain ⟨p,hp⟩ := CharP.exists K
  have : Fact p.Prime := ⟨CharP.char_is_prime K p⟩
  let L := FiniteField.Extension K p 3
  let := Fintype.ofFinite L
  have hc : Nat.card L = Nat.card K ^ 3 := FiniteField.natCard_extension _ _ _
  have h : 6 ≤ (Finset.univ : Finset L).card := by
    rw [Finset.card_univ,Fintype.card_eq_nat_card,hc]
    exact (show 6 ≤ 2^3 by decide).trans (Nat.pow_le_pow_left Finite.one_lt_card _)
  let l := (Finset.univ : Finset L).toList.take 6
  have hl : l.length = 6 := by simpa [l] using h
  have hn : l.Nodup := (Finset.nodup_toList _).take
  exact ⟨L,inferInstance,inferInstance,algebraMap K L,inferInstance,l,hl,by
    rw [List.toFinset_card_of_nodup hn,hl]; decide,hc⟩

theorem rational_grid : 5 < ([0,1,2,3,4,5] : List ℚ).toFinset.card := by decide

end TTOrder.Six
