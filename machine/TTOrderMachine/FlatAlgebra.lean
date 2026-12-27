module

public import TTOrder.Cost.FlatAlgebra
public import TTOrderMachine.Characters.Matrix
public import TTOrderMachine.ScanTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain

/-! For fixed matrix order the number of closure rounds is constant.
Each round uses multiplication and prefix ranks on a list of
unrestricted length. -/

@[expose] public section
namespace TTOrder.FlatAlgebra

open Cslib.Encoding Turing.MultiTapeTM ComputableInPolyTime
open Characters (encMat Arithmetic entry_time mul_time)
open Prepare (Mat products central)
open RawBasis (RankTime)

variable {K X : Type} [Field K] {j : ℕ} {d : X ↪ List Bool} {e : K ↪ List Bool}
  {x y : X → List (Mat K j)}

noncomputable abbrev enc (j : ℕ) (e : K ↪ List Bool) := encList (encMat j e)

theorem row_time {a : X → Mat K j} (ha : ComputableInPolyTime a d (encMat j e)) :
    ComputableInPolyTime (fun p => row (a p)) d (encList e) :=
  mapConst (List.finRange (j*j)) (f := fun p => flatten (a p)) (fun k _ =>
    entry_time ha (const (finProdFinEquiv.symm k).1) (const (finProdFinEquiv.symm k).2))

theorem dimension_time (hr : RankTime e) (hx : ComputableInPolyTime x d (enc j e)) :
    ComputableInPolyTime (fun p => dimension (x p)) d encUnary := by
  unfold RawBasis.RankTime at hr
  have ha := mapWithInput (f := fun _ => row) hx (row_time (snd d (encMat j e)))
  exact hr.comp (ha.prod (const (j*j)))

theorem contains_time (hr : RankTime e) (hx : ComputableInPolyTime x d (enc j e))
    (hy : ComputableInPolyTime y d (enc j e)) :
    ComputableInPolyTime (fun p => contains (x p) (y p)) d encBool :=
  unary_le' (dimension_time hr ((listAppend _).comp (hx.prod hy))) (dimension_time hr hx)

theorem prune_time (hr : RankTime e) (hx : ComputableInPolyTime x d (enc j e)) :
    ComputableInPolyTime (fun p => prune (x p)) d (enc j e) := by
  have hp := fst d encUnary
  have hi := snd d encUnary
  have h₁ := dimension_time hr (listTakeWithInput (hx.comp hp) hi)
  have h₂ := dimension_time hr (listTakeWithInput (hx.comp hp) (unary_succ.comp hi))
  have h := filterWithInput (test := fun p i => decide
    (dimension ((x p).take i) < dimension ((x p).take (i+1))))
    (range.comp ((length_list _).comp hx)) (unary_lt' h₁ h₂)
  exact mapWithInput (f := fun p i => (x p).getD i 0) h (listGetDWithInput (hx.comp hp) hi 0)

theorem products_time (op : Arithmetic e) (hx : ComputableInPolyTime x d (enc j e))
    (hy : ComputableInPolyTime y d (enc j e)) :
    ComputableInPolyTime (fun p => products (x p) (y p)) d (enc j e) := by
  have hp := fst d (encMat j e)
  have ha := snd d (encMat j e)
  have hq := fst (encProd d (encMat j e)) (encMat j e)
  have hb := snd (encProd d (encMat j e)) (encMat j e)
  have h := flatMapWithInput (f := fun p a => (y p).map (fun b => a*b)) hx
    (mapWithInput (f := fun p b => p.2*b) (hy.comp hp) (mul_time op (ha.comp hq) hb))
  have hp' (a b : List (Mat K j)) :
      a ×ˢ b = a.flatMap (fun u => b.map (fun v => (u,v))) := rfl
  simpa only [products,hp',List.map_flatMap,List.map_map,Function.comp_def] using
    (listAppend _).comp (hy.prod h)

theorem powers_time (op : Arithmetic e) (hr : RankTime e) (hx : ComputableInPolyTime x d (enc j e))
    (t : ℕ) : ComputableInPolyTime (fun p => powers (x p) t) d (enc j e) := by
  induction t with
  | zero => exact const [1]
  | succ t ih => exact prune_time hr (products_time op hx ih)

theorem basis_time (op : Arithmetic e) (hr : RankTime e) (hx : ComputableInPolyTime x d (enc j e)) :
    ComputableInPolyTime (fun p => basis (x p)) d (enc j e) :=
  powers_time op hr hx (j*j+1)

theorem central_time [DecidableEq K] (op : Arithmetic e) (hx : ComputableInPolyTime x d (enc j e)) :
    ComputableInPolyTime (fun p => central (x p)) d encBool := by
  have hp := fst d (encMat j e)
  have ha := snd d (encMat j e)
  have hq := fst (encProd d (encMat j e)) (encMat j e)
  have hb := snd (encProd d (encMat j e)) (encMat j e)
  exact allWithInput (test := fun p a => (x p).all fun b => decide (a*b = b*a)) hx
    (allWithInput (test := fun (p : X × Mat K j) b => decide (p.2*b = b*p.2)) (hx.comp hp)
      (decide_eq' (mul_time op (ha.comp hq) hb) (mul_time op hb (ha.comp hq))))

variable [DecidableEq K]

structure Fast (j : ℕ) (e : K ↪ List Bool) : Prop where
  basis : ComputableInPolyTime (FlatAlgebra.basis (K := K) (j := j)) (enc j e) (enc j e)
  dimension : ComputableInPolyTime (FlatAlgebra.dimension (K := K) (j := j)) (enc j e) encUnary
  contains : ComputableInPolyTime (fun p : List (Mat K j) × List (Mat K j) =>
    FlatAlgebra.contains p.1 p.2) (encProd (enc j e) (enc j e)) encBool
  central : ComputableInPolyTime (Prepare.central (K := K) (j := j)) (enc j e) encBool

theorem fast (j : ℕ) (op : Arithmetic e) (hr : RankTime e) : Fast j e :=
  ⟨basis_time op hr id',dimension_time hr id',contains_time hr (fst _ _) (snd _ _),central_time op id'⟩

theorem rational_time (j : ℕ) : Fast j encRat :=
  fast j Characters.rational_arithmetic RawBasis.rational_rank_time

theorem finite_time (K : Type) [Field K] [Fintype K] [DecidableEq K] (j : ℕ) :
    Fast j (encFinite K) :=
  fast j (Characters.finite_arithmetic K) (RawBasis.finite_rank_time K)

end TTOrder.FlatAlgebra
