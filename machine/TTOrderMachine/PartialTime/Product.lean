module

public import TTOrder.Cost.Partial.Basic
public import TTOrderMachine.ScanTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain

/-! Fixed-order probes for the two sides of a partial cut and for
a contraction shared by all factors outside the cut. -/

@[expose] public section
namespace TTOrder.Partial

open Cslib.Encoding Turing.MultiTapeTM ComputableInPolyTime Local RawBasis

variable {K X : Type} {j : ℕ} {d : X ↪ List Bool} {e : K ↪ List Bool}

abbrev encSymbol (e : K ↪ List Bool) := encProd (encList encUnary) (encList e)
abbrev encLayer (e : K ↪ List Bool) := encProd (Flat.encBlock e) (encProd encBool encBool)

variable [Field K] {t : X → Layer K} {z : X → Symbol K}

theorem choices_time (S : Finset K) (e : K ↪ List Bool) (j : ℕ) :
    ComputableInPolyTime (choices S j) encUnary (encList (encSymbol e)) := by
  have hx := snd encUnary (encList encUnary)
  exact flatMapWithInput (f := fun _ x => (weights S j).map fun l => (x,l))
    (tuples_time j) (mapConst (weights S j) (f := fun (q : ℕ × List ℕ) l => (q.2,l))
      (fun l _ => hx.prod (const l)))

theorem probe_time (j : ℕ) (op : Operations e) {m : X → Mode} {a b k : X → ℕ}
    (hm : ComputableInPolyTime m d (encProd encBool encBool))
    (hz : ComputableInPolyTime z d (encSymbol e)) (ha : ComputableInPolyTime a d encUnary)
    (hb : ComputableInPolyTime b d encUnary) (hk : ComputableInPolyTime k d encUnary) :
    ComputableInPolyTime (fun p => probe j (m p) (z p) (a p) (b p) (k p)) d e := by
  have hl := decide_eq' hk (listGetDWithInput (fst' hz) ha 0)
  have hr := decide_eq' hk (listGetDWithInput (fst' hz) hb 0)
  have h : ComputableInPolyTime (fun p => (List.range j).map fun i =>
      if decide (k p = (z p).1.getD i 0) then (z p).2.getD i 0 else 0) d (encList e) := by
    refine mapConst _ (f := fun p i =>
      if decide (k p = (z p).1.getD i 0) then (z p).2.getD i 0 else 0) ?_
    intro i _
    exact ite' (decide_eq' hk (listGetDWithInput (fst' hz) (const i) 0))
      (listGetDWithInput (snd' hz) (const i) 0) (const 0)
  exact ite' (fst' hm) (ite' hl (const 1) (const 0))
    (ite' (snd' hm) (ite' hr (const 1) (const 0)) (op.sum.comp h))

theorem factor_time (j : ℕ) (op : Operations e) {a b x y : X → ℕ}
    (ht : ComputableInPolyTime t d (encLayer e)) (hz : ComputableInPolyTime z d (encSymbol e))
    (ha : ComputableInPolyTime a d encUnary) (hb : ComputableInPolyTime b d encUnary)
    (hx : ComputableInPolyTime x d encUnary) (hy : ComputableInPolyTime y d encUnary) :
    ComputableInPolyTime (fun p => factor j (t p) (z p) (a p) (b p) (x p) (y p)) d e := by
  have hp := fst d encUnary
  have hk := snd d encUnary
  have hw := probe_time j op ((snd' ht).comp hp) (hz.comp hp) (ha.comp hp) (hb.comp hp) hk
  have hc := coreAt_time ((fst' ht).comp hp) hk (hx.comp hp) (hy.comp hp)
  exact op.sum.comp (mapWithInput (f := fun p k =>
    probe j (t p).2 (z p) (a p) (b p) k * coreAt (t p).1 k (x p) (y p))
    (range.comp (fst' (fst' ht))) (op.mul.comp (hw.prod hc)))

theorem productAt_time (op : Operations e) {s : X → Perm j} {x y : X → List ℕ}
    (ht : ComputableInPolyTime t d (encLayer e)) (hz : ComputableInPolyTime z d (encSymbol e))
    (hs : ComputableInPolyTime s d (encFinite (Perm j)))
    (hx : ComputableInPolyTime x d (encList encUnary)) (hy : ComputableInPolyTime y d (encList encUnary)) :
    ComputableInPolyTime (fun p => productAt (t p) (z p) (s p) (x p) (y p)) d e := by
  let f (p : X) (b : Fin j) := factor j (t p) (z p) (s p b).val b.val
    ((x p).getD b.val 0) ((y p).getD b.val 0)
  have h : ComputableInPolyTime (fun p => (List.finRange j).map (f p)) d (encList e) := by
    refine mapConst _ (f := f) ?_
    intro b _
    have ha : ComputableInPolyTime (fun p => (s p b).val) d encUnary :=
      (of_finite (fun σ : Perm j => (σ b).val)).comp hs
    exact factor_time j op ht hz ha (const b.val)
      (listGetDWithInput hx (const b.val) 0) (listGetDWithInput hy (const b.val) 0)
  exact op.prod.comp h

end TTOrder.Partial
