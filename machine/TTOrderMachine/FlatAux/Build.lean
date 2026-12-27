module

public import TTOrder.Cost.FlatAux.Layer
public import TTOrderMachine.FlatChannels.Update
public import TTOrderMachine.BuildTime
public import TTOrderMachine.FlatHigh
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div

/-! Computing the channel-diagonal train by polynomially many direct
entry computations, including the output cores and initial summation. -/

@[expose] public section
namespace TTOrder.FlatAux
open Auxiliary Product Encoding Local Cslib.Encoding Turing.MultiTapeTM ComputableInPolyTime

variable {K X : Type} [Field K] {d : X ↪ List Bool} {e : K ↪ List Bool}
  {m x a b : X → ℕ} {t : X → FlatChannels.Layer K} {g : X → Flat.Block K}
  {u : X → Flat.Data K} {l r B : X → Queue.Word} {z : X → FlatPivot.Raw K}
  {O : X → Output K}

abbrev encOutput (e : K ↪ List Bool) := encList (encList e)

omit [Field K] in
theorem adjust_time (ht : ComputableInPolyTime t d (FlatChannels.encLayer e))
    (hx : ComputableInPolyTime x d encUnary) :
    ComputableInPolyTime (fun p => adjust (t p) (x p)) d (FlatChannels.encLayer e) := by
  have hf := bool_and' ht.snd'.snd'.fst' (bool_not.comp (decide_eq' hx (const 0)))
  exact ht.fst'.prod (ht.snd'.fst'.prod (hf.prod ht.snd'.snd'.snd'))

theorem entry_time (j : ℕ) (op : Operations e)
    (ht : ComputableInPolyTime t d (FlatChannels.encLayer e))
    (hx : ComputableInPolyTime x d encUnary) (ha : ComputableInPolyTime a d encUnary)
    (hb : ComputableInPolyTime b d encUnary) :
    ComputableInPolyTime (fun p => entry j (t p) (x p) (a p) (b p)) d e := by
  have hp := ht.fst'.snd'.fst'
  have hq := ht.fst'.snd'.snd'.fst'
  have hc := unary_div' ha hp
  have hv := FlatChannels.factor_time j op (adjust_time ht hx) (unary_sub' hx (const 1))
    (unary_div' hc (const j)) (unary_mod' hc (const j)) (unary_mod' ha hp) (unary_mod' hb hq)
  exact ite' (decide_eq' hc (unary_div' hb hq)) hv (const 0)

theorem layer_time (j : ℕ) (op : Operations e)
    (ht : ComputableInPolyTime t d (FlatChannels.encLayer e)) :
    ComputableInPolyTime (fun p => layer j (t p)) d (Flat.encBlock e) :=
  FlatBuild.make_time (f := fun p => entry j (t p)) (unary_succ.comp ht.fst'.fst')
    (unary_mul' (const (j*j)) ht.fst'.snd'.fst')
    (unary_mul' (const (j*j)) ht.fst'.snd'.snd'.fst')
    (fun hx ha hb => entry_time j op (ht.comp (fst _ _)) hx ha hb)

theorem coef_time (ho : ComputableInPolyTime O d (encOutput e))
    (hx : ComputableInPolyTime x d encUnary) (ha : ComputableInPolyTime a d encUnary)
    (hb : ComputableInPolyTime b d encUnary) :
    ComputableInPolyTime (fun p => coef (O p) (x p) (a p) (b p)) d e :=
  listGetDWithInput (listGetDWithInput ho hx []) (unary_add' (unary_mul' ha (const 3)) hb) 0

theorem ends_time (j : ℕ) (ho : ComputableInPolyTime O d (encOutput e)) :
    ComputableInPolyTime (fun p => ends j (O p)) d (Flat.encData e) := by
  have hf := FlatBuild.make_time (f := fun p u c v => coef (O p) c u v)
    (const 3) (const (j*j)) (const 3)
    (fun hu hc hv => coef_time (ho.comp (fst _ _)) hc hu hv)
  exact (cons (Flat.encBlock e)).comp (hf.prod (const
    [FlatBuild.make 3 3 1 (fun v u _ => if decide (u = v) then (1 : K) else 0)]))

theorem close_time (op : Operations e) (hg : ComputableInPolyTime g d (Flat.encBlock e)) :
    ComputableInPolyTime (fun p => close (g p)) d (Flat.encBlock e) := by
  apply FlatBuild.make_time (f := fun p x _ b => ((List.range (g p).2.1).map fun a =>
    coreAt (g p) x a b).sum) hg.fst' (const 1) hg.snd'.snd'.fst'
  intro x _ b hx _ hb
  have hp := fst d encUnary
  have hq := fst (encProd d encUnary) encUnary
  exact op.sum.comp (mapWithInput (f := fun (p : X × ℕ) a => coreAt (g p.1) (x p) a (b p))
    (range.comp (hg.snd'.fst'.comp hp)) (coreAt_time (hg.comp (hp.comp hq)) (hx.comp hq)
      (snd _ _) (hb.comp hq)))

theorem finish_time (op : Operations e) (hu : ComputableInPolyTime u d (Flat.encData e)) :
    ComputableInPolyTime (fun p => finish (u p)) d (Flat.encData e) :=
  (cons (Flat.encBlock e)).comp ((close_time op (listHeadDWithInput hu (const default))).prod
    (listDropWithInput hu (const 1)))

theorem build_time (j : ℕ) (op : Operations e) (hu : ComputableInPolyTime u d (Flat.encData e))
    (hl : ComputableInPolyTime l d FlatBook.wordCode)
    (hr : ComputableInPolyTime r d FlatBook.wordCode)
    (hb : ComputableInPolyTime B d FlatBook.wordCode)
    (hz : ComputableInPolyTime z d (FlatPivot.encRaw e))
    (ho : ComputableInPolyTime O d (encOutput e)) :
    ComputableInPolyTime (fun p => build j (u p) (l p) (r p) (B p) (z p) (O p)) d
      (Flat.encData e) := by
  have h := FlatChannels.layers_time hu hl hr hb hz
  have hm := mapWithInput (f := fun _ => layer j) h (layer_time j op (snd _ _))
  exact finish_time op ((listAppend (Flat.encBlock e)).comp (hm.prod (ends_time j ho)))

end TTOrder.FlatAux
