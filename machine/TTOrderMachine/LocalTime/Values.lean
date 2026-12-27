module

public import TTOrderMachine.LocalTime.Read
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership

/-! Polynomial-time field expressions at one entry of the local test.
The permutation is fixed within each product. -/

@[expose] public section
namespace TTOrder.Local

open Cslib.Encoding Turing.MultiTapeTM ComputableInPolyTime

variable {K X : Type} [Field K] {j : ℕ}
  {d : X ↪ List Bool} {e : K ↪ List Bool}

theorem product_time (op : Operations e) {g : X → Flat.Block K} {l : X → Bool}
    {z x y : X → List ℕ} {s : X → Perm j}
    (hg : ComputableInPolyTime g d (Flat.encBlock e)) (hl : ComputableInPolyTime l d encBool)
    (hz : ComputableInPolyTime z d (encList encUnary)) (hs : ComputableInPolyTime s d (encFinite (Perm j)))
    (hx : ComputableInPolyTime x d (encList encUnary)) (hy : ComputableInPolyTime y d (encList encUnary)) :
    ComputableInPolyTime (fun p => product (g p) (l p) (z p) (s p) (x p) (y p)) d e := by
  let f (p : X) (i : Fin j) := coreAt (g p)
    ((z p).getD (if l p then (s p i).val else i.val) 0) ((x p).getD i.val 0) ((y p).getD i.val 0)
  have h : ComputableInPolyTime (fun p => (List.finRange j).map (f p)) d (encList e) := by
    refine mapConst _ (f := f) ?_
    intro i _
    have hsi : ComputableInPolyTime (fun p => (s p i).val) d encUnary :=
      (of_finite (fun r : Perm j => (r i).val)).comp hs
    exact coreAt_time hg (listGetDWithInput hz (ite' hl hsi (const i.val)) 0)
      (listGetDWithInput hx (const i.val) 0) (listGetDWithInput hy (const i.val) 0)
  exact op.prod.comp h

theorem lhs_time (op : Operations e) {A : X → Raw K j} {z x : X → List ℕ}
    {a : X → ℕ} {s : X → Perm j}
    (hA : ComputableInPolyTime A d (encRaw e j)) (hz : ComputableInPolyTime z d (encList encUnary))
    (ha : ComputableInPolyTime a d encUnary) (hs : ComputableInPolyTime s d (encFinite (Perm j)))
    (hx : ComputableInPolyTime x d (encList encUnary)) :
    ComputableInPolyTime (fun p => lhs (A p) (z p) (a p) (s p) (x p)) d e := by
  let f (p : X) (i : ℕ) := coeff (A p) (z p) (a p) i * row (A p) i (s p) (x p)
  have h : ComputableInPolyTime (fun p => (List.range (A p).1).map (f p)) d (encList e) := by
    refine mapWithInput (f := f) (range.comp (fst' hA)) ?_
    have hp := fst d encUnary
    have hi := snd d encUnary
    have hc := coeff_time (hA.comp hp) (hz.comp hp) (ha.comp hp) hi
    have hr := row_time (hA.comp hp) hi (hs.comp hp) (hx.comp hp)
    exact op.mul.comp (hc.prod hr)
  exact op.sum.comp h

theorem rhs_time (op : Operations e) {B : X → Raw K j} {g : X → Flat.Block K}
    {l : X → Bool} {z x : X → List ℕ} {a : X → ℕ} {s : X → Perm j}
    (hB : ComputableInPolyTime B d (encRaw e j)) (hg : ComputableInPolyTime g d (Flat.encBlock e))
    (hl : ComputableInPolyTime l d encBool) (hz : ComputableInPolyTime z d (encList encUnary))
    (ha : ComputableInPolyTime a d encUnary) (hs : ComputableInPolyTime s d (encFinite (Perm j)))
    (hx : ComputableInPolyTime x d (encList encUnary)) :
    ComputableInPolyTime (fun p => rhs (B p) (g p) (l p) (z p) (a p) (s p) (x p)) d e := by
  let f (p : X) (y : List ℕ) := product (g p) (l p) (z p) (s p) (x p) y * row (B p) (a p) (s p) y
  have h : ComputableInPolyTime (fun p => (tuples j (g p).2.2.1).map (f p)) d (encList e) := by
    refine mapWithInput (f := f) ((tuples_time j).comp (fst' (snd' (snd' hg)))) ?_
    have hp := fst d (encList encUnary)
    have hy := snd d (encList encUnary)
    have hf := product_time op (hg.comp hp) (hl.comp hp) (hz.comp hp) (hs.comp hp) (hx.comp hp) hy
    have hr := row_time (hB.comp hp) (ha.comp hp) (hs.comp hp) hy
    exact op.mul.comp (hf.prod hr)
  exact op.sum.comp h

theorem signed_time (op : Operations e) {A : X → Raw K j} {a : X → ℕ}
    (hA : ComputableInPolyTime A d (encRaw e j)) (ha : ComputableInPolyTime a d encUnary) :
    ComputableInPolyTime (fun p => signed (A p) (a p)) d e := by
  let f (p : X) (s : Perm j) :=
    (↑(↑(Equiv.Perm.sign s) : ℤ) : K) * row (A p) (a p) s (List.replicate j 0)
  have h : ComputableInPolyTime (fun p => (perms j).map (f p)) d (encList e) := by
    refine mapConst _ (f := f) ?_
    intro s _
    exact op.mul.comp ((const (↑(↑(Equiv.Perm.sign s) : ℤ) : K)).prod
      (row_time hA ha (const s) (const (List.replicate j 0))))
  exact op.sum.comp h

end TTOrder.Local
