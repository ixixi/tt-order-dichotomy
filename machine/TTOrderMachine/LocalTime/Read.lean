module

public import TTOrderMachine.LocalTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership

/-! The depth of tuple generation is fixed. Table access keeps the first
match, and a missing key returns zero, also on malformed witnesses. -/

@[expose] public section
namespace TTOrder.Local

open Cslib.Encoding Turing.MultiTapeTM ComputableInPolyTime

variable {K X : Type} [Field K] {j : ℕ}
  {d : X ↪ List Bool} {e : K ↪ List Bool}

theorem tuples_time (j : ℕ) :
    ComputableInPolyTime (tuples j) encUnary (encList (encList encUnary)) := by
  induction j with
  | zero => exact const [[]]
  | succ j ih =>
    exact flatMapWithInput (f := fun n x => (tuples j n).map (x :: ·)) range
      (mapWithInput (f := fun p a => p.2 :: a) (ih.comp (fst encUnary encUnary))
        ((cons encUnary).comp ((snd' (fst' id')).prod (snd' id'))))

theorem fetch_time {Y : Type} [DecidableEq Y] {f : Y ↪ List Bool}
    {l : X → List (Y × K)} {x : X → Y}
    (hl : ComputableInPolyTime l d (encList (encProd f e))) (hx : ComputableInPolyTime x d f) :
    ComputableInPolyTime (fun p => fetch (l p) (x p)) d e := by
  have h := filterWithInput (test := fun p a => decide (a.1 = x p)) hl
    (decide_eq' (fst' (snd' id')) (hx.comp (fst' id')))
  exact listGetDWithInput (mapWithInput (f := fun _ a => a.2) h (snd' (snd' id'))) (const 0) 0

theorem row_time {A : X → Raw K j} {a : X → ℕ} {s : X → Perm j} {x : X → List ℕ}
    (hA : ComputableInPolyTime A d (encRaw e j)) (ha : ComputableInPolyTime a d encUnary)
    (hs : ComputableInPolyTime s d (encFinite (Perm j))) (hx : ComputableInPolyTime x d (encList encUnary)) :
    ComputableInPolyTime (fun p => row (A p) (a p) (s p) (x p)) d e :=
  fetch_time (fst' (snd' hA)) (ha.prod (hs.prod hx))

theorem coeff_time {A : X → Raw K j} {z : X → List ℕ} {a i : X → ℕ}
    (hA : ComputableInPolyTime A d (encRaw e j)) (hz : ComputableInPolyTime z d (encList encUnary))
    (ha : ComputableInPolyTime a d encUnary) (hi : ComputableInPolyTime i d encUnary) :
    ComputableInPolyTime (fun p => coeff (A p) (z p) (a p) (i p)) d e :=
  fetch_time (snd' (snd' hA)) (hz.prod (ha.prod hi))

theorem coreAt_time {g : X → Flat.Block K} {x a b : X → ℕ}
    (hg : ComputableInPolyTime g d (Flat.encBlock e))
    (hx : ComputableInPolyTime x d encUnary) (ha : ComputableInPolyTime a d encUnary)
    (hb : ComputableInPolyTime b d encUnary) :
    ComputableInPolyTime (fun p => coreAt (g p) (x p) (a p) (b p)) d e :=
  let ix := unary_add' (unary_mul' hx (fst' (snd' hg))) ha
  let iy := unary_add' (unary_mul' ix (fst' (snd' (snd' hg)))) hb
  listGetDWithInput (snd' (snd' (snd' hg))) iy 0

end TTOrder.Local
