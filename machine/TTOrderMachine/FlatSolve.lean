module

public import TTOrder.Cost.FlatSolve
public import TTOrderMachine.LocalTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Rat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain

/-! For fixed b, all determinants use fixed lists of permutations and
coordinates. The machine evaluates the same expressions as the
reconstruction proof, including division by zero on arbitrary inputs. -/

@[expose] public section
namespace TTOrder.FlatSolve

open Cslib.Encoding Turing.MultiTapeTM ComputableInPolyTime SweepWork

variable {K X : Type} [Field K] {d : X ↪ List Bool} {e : K ↪ List Bool} {r : ℕ}

abbrev Args (K : Type) := ℕ × List (List K) × List K × ℕ
abbrev encArgs (e : K ↪ List Bool) :=
  encProd encUnary (encProd (encList (encList e)) (encProd (encList e) encUnary))

def DivTime (e : K ↪ List Bool) : Prop :=
  ComputableInPolyTime (fun p : K × K => p.1 / p.2) (encProd e e) e

theorem determinant_time (op : Local.Operations e) {M : X → Matrix (Fin r) (Fin r) K}
    (hm : ∀ i l, ComputableInPolyTime (fun p => M p i l) d e) :
    ComputableInPolyTime (fun p => (Recover.detTerm (M p)).eval) d e := by
  let f (p : X) (σ : Equiv.Perm (Fin r)) :=
    (↑(↑(Equiv.Perm.sign σ) : ℤ) : K) * ((enum (Fin r)).map fun i => M p (σ i) i).prod
  have h : ComputableInPolyTime (fun p => (enum (Equiv.Perm (Fin r))).map (f p)) d (encList e) := by
    refine mapConst _ (f := f) ?_
    intro σ _
    have hp := mapConst (enum (Fin r)) (f := fun p i => M p (σ i) i) (fun i _ => hm (σ i) i)
    exact op.mul.comp ((const (↑(↑(Equiv.Perm.sign σ) : ℤ) : K)).prod (op.prod.comp hp))
  simpa only [Recover.detTerm,Term.eval_sum,Term.eval,Term.eval_prod,f,Function.comp_def] using
    op.sum.comp h

theorem quotient_time (op : Local.Operations e) (hd : DivTime e)
    {M : X → Matrix (Fin r) (Fin r) K} {x : X → Fin r → K}
    (hm : ∀ i l, ComputableInPolyTime (fun p => M p i l) d e)
    (hx : ∀ i, ComputableInPolyTime (fun p => x p i) d e) (a : Fin r) :
    ComputableInPolyTime (fun p => (Recover.quotient (M p) (x p) a).eval) d e := by
  have hu := determinant_time op (M := fun p => (M p).updateCol a (x p)) (by
    intro i l
    simp only [Matrix.updateCol_apply]
    by_cases h : l = a
    · simpa only [ite_eq_left h] using hx i
    · simpa only [ite_eq_right h] using hm i l)
  unfold DivTime at hd
  simp only [Recover.quotient,Term.eval]
  have hm0 := determinant_time op (M := M) hm
  have htime := hd.comp (hu.prod hm0)
  simpa only [Function.comp_def] using htime

theorem coordinates_time (op : Local.Operations e) (hd : DivTime e) (r : ℕ)
    {M : X → List (List K)} {x : X → List K}
    (hm : ComputableInPolyTime M d (encList (encList e)))
    (hx : ComputableInPolyTime x d (encList e)) :
    ComputableInPolyTime (fun p => coordinates r (M p) (x p)) d (encList e) := by
  let A (p : X) := Matrix.of fun i l : Fin r => ((M p).getD i.val []).getD l.val 0
  let y (p : X) (i : Fin r) := (x p).getD i.val 0
  have hA (i l : Fin r) : ComputableInPolyTime (fun p => A p i l) d e :=
    listGetDWithInput (listGetDWithInput hm (const i.val) []) (const l.val) 0
  have hy (i : Fin r) : ComputableInPolyTime (fun p => y p i) d e :=
    listGetDWithInput hx (const i.val) 0
  unfold coordinates
  simp only [List.ofFn_eq_map]
  exact mapConst (List.finRange r) (f := fun p a => (Recover.quotient (A p) (y p) a).eval)
    (fun a _ => quotient_time op hd hA hy a)

theorem solve_time (op : Local.Operations e) (hd : DivTime e) (b : ℕ) :
    ComputableInPolyTime (fun p : Args K => solve b p.1 p.2.1 p.2.2.1 p.2.2.2) (encArgs e) e := by
  induction b with
  | zero => exact const 0
  | succ b ih =>
    have hp : ComputableInPolyTime (fun p => p) (encArgs e) (encArgs e) := id'
    have hm := fst' (snd' hp)
    have hx := fst' (snd' (snd' hp))
    have hk := snd' (snd' (snd' hp))
    have hv := listGetDWithInput (coordinates_time op hd (b+1) hm hx) hk 0
    exact ite' (decide_eq' (fst' hp) (const (b+1))) hv ih

theorem finite_time (K : Type) [Field K] [Finite K] (b : ℕ) :
    ComputableInPolyTime (fun p : Args K => solve b p.1 p.2.1 p.2.2.1 p.2.2.2)
      (encArgs (encFinite K)) (encFinite K) :=
  solve_time (Local.finite_operations K) (of_finite _) b

theorem rational_time (b : ℕ) :
    ComputableInPolyTime (fun p : Args ℚ => solve b p.1 p.2.1 p.2.2.1 p.2.2.2)
      (encArgs encRat) encRat :=
  solve_time Local.rational_operations rat_div b

end TTOrder.FlatSolve
