module

public import TTOrderMachine.FlatFactor.Size
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership

/-! Time certificates for the complete contraction sweep with a
unary input-size parameter. -/

@[expose] public section
namespace TTOrder.FlatFactor

open Encoding Cslib.Encoding Turing.MultiTapeTM ComputableInPolyTime

variable {K X : Type} {e : K ↪ Bits} {d : X ↪ Bits} {b : ℕ → ℕ}
  {n : X → ℕ} {g h : X → Flat.Block K} {u : X → Flat.Data K}

theorem limit_time (hb : ComputableInPolyTime b encUnary encUnary) :
    ComputableInPolyTime (fun N => limit (b N) N) encUnary encUnary :=
  unary_add' (unary_add' (unary_mul' (const 6) id') (const 3))
    (unary_mul' (unary_mul' (unary_mul' id' id') id')
      (unary_add' (unary_mul' (const 2) hb) (const 1)))

theorem growth_time (hb : ComputableInPolyTime b encUnary encUnary) :
    ComputableInPolyTime (fun N => growth (b N) N) encUnary encUnary :=
  unary_add' (unary_mul' (const 2) (limit_time hb)) (const 1)

theorem push_time (hb : ComputableInPolyTime b encUnary encUnary)
    (hn : ComputableInPolyTime n d encUnary)
    (hg : ComputableInPolyTime g d (Flat.encBlock e))
    (hu : ComputableInPolyTime u d (Flat.encData e)) :
    ComputableInPolyTime (fun p => push (fits e (b (n p)) (n p)) (g p) (u p))
      d (Flat.encData e) := by
  have hw : ComputableInPolyTime (fun v => Flat.encBlock e v) (Flat.encBlock e) encBits :=
    of_eq fun _ => rfl
  exact ite' (unary_le' (length_bits.comp (hw.comp hg)) ((limit_time hb).comp hn))
    ((cons _).comp (hg.prod hu)) hu

theorem marked_time {x J : X → List ℕ}
    (hu : ComputableInPolyTime u d (Flat.encData e))
    (hx : ComputableInPolyTime x d (encList encUnary))
    (hj : ComputableInPolyTime J d (encList encUnary)) :
    ComputableInPolyTime (fun p => marked (u p) (x p) (J p)) d (encList (encLayer e)) := by
  have hl := range.comp ((length_list _).comp hu)
  have hv := mapWithInput (f := fun p i => decide (i ∈ J p)) hl
    (decide_mem (hj.comp (fst d encUnary)) (snd d encUnary))
  exact (zip (Flat.encBlock e) (encProd encUnary encBool)).comp
    (hu.prod ((zip encUnary encBool).comp (hx.prod hv)))

variable [Field K]

theorem cell_time (op : Local.Operations e) {a b i j : X → ℕ}
    (hg : ComputableInPolyTime g d (Flat.encBlock e))
    (hh : ComputableInPolyTime h d (Flat.encBlock e))
    (ha : ComputableInPolyTime a d encUnary) (hb : ComputableInPolyTime b d encUnary)
    (hi : ComputableInPolyTime i d encUnary) (hj : ComputableInPolyTime j d encUnary) :
    ComputableInPolyTime (fun p => cell (g p) (h p) (a p) (b p) (i p) (j p)) d e := by
  have hp := fst d encUnary
  have hk := snd d encUnary
  have hu := Local.coreAt_time (hg.comp hp) (ha.comp hp) (hi.comp hp) hk
  have hv := Local.coreAt_time (hh.comp hp) (hb.comp hp) hk (hj.comp hp)
  have hq := fst' (snd' (snd' hg))
  exact op.sum.comp (mapWithInput (f := fun p k =>
    Local.coreAt (g p) (a p) (i p) k * Local.coreAt (h p) (b p) k (j p))
    (range.comp hq) (op.mul.comp (hu.prod hv)))

theorem product_time (op : Local.Operations e) {z : X → ℕ} {keep : X → Bool}
    (hg : ComputableInPolyTime g d (Flat.encBlock e))
    (hh : ComputableInPolyTime h d (Flat.encBlock e))
    (hz : ComputableInPolyTime z d encUnary) (hk : ComputableInPolyTime keep d encBool) :
    ComputableInPolyTime (fun p => product (g p) (h p) (z p) (keep p)) d (Flat.encBlock e) := by
  have hm := ite' hk (fst' hg) (fst' hh)
  have hp := fst' (snd' hg)
  have hq := fst' (snd' (snd' hh))
  have hy := fst d encUnary
  exact FlatBuild.make_time (f := fun p x => cell (g p) (h p)
    (if keep p then x else z p) (if keep p then 0 else x)) hm hp hq
    (fun hx hi hj => cell_time op (hg.comp hy) (hh.comp hy)
      (ite' (hk.comp hy) hx (hz.comp hy)) (ite' (hk.comp hy) (const 0) hx) hi hj)

theorem step_time (op : Local.Operations e) (hb : ComputableInPolyTime b encUnary encUnary)
    {t : X → Layer K} {s : X → State K} (hn : ComputableInPolyTime n d encUnary)
    (ht : ComputableInPolyTime t d (encLayer e)) (hs : ComputableInPolyTime s d (encState e)) :
    ComputableInPolyTime (fun p => step (fits e (b (n p)) (n p)) (t p) (s p)) d (encState e) := by
  have hk := snd' (snd' ht)
  have hu := snd' hs
  have ha := push_time hb hn (fst' ht) hu
  have hg := product_time op (fst' ht) (listGetDWithInput hu (const 0) default)
    (fst' (snd' ht)) hk
  have hv := push_time hb hn hg ((listTail _).comp hu)
  exact (bool_or' hk (fst' hs)).prod (ite' (bool_and' hk (fst' hs)) ha hv)

theorem run_time (op : Local.Operations e) (hb : ComputableInPolyTime b encUnary encUnary)
    {x J : X → List ℕ} (hn : ComputableInPolyTime n d encUnary)
    (hu : ComputableInPolyTime u d (Flat.encData e))
    (hx : ComputableInPolyTime x d (encList encUnary))
    (hj : ComputableInPolyTime J d (encList encUnary)) :
    ComputableInPolyTime (fun p => run (fits e (b (n p)) (n p)) (u p) (x p) (J p))
      d (Flat.encData e) := by
  let f (N : ℕ) (s : State K) (t : Layer K) := step (fits e (b N) N) t s
  let henc := encProd encUnary (encState e)
  have hp := fst henc (encLayer e)
  have hf := step_time op hb (fst' hp) (snd henc (encLayer e)) (snd' hp)
  have hrev := (listReverse _).comp (marked_time hu hx hj)
  have hsize := ((growth_time hb).comp hn).polyBounded
  have hfold := foldlWith_of_bounded_growth (encA := encLayer e) (step := f)
    hn hrev (const (start K)) hf hsize (fun _ s t _ => step_bound s t)
  simp only [run,sweep,List.foldr_eq_foldl_reverse]
  exact snd' hfold

end TTOrder.FlatFactor
