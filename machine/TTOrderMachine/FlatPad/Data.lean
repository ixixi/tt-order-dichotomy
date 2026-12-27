module

public import TTOrder.Cost.FlatPad
public import TTOrderMachine.BuildTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain

/-! Padding copies coefficients or inserts zero and one. All
dimensions are unary, including the number of fresh paths. -/

@[expose] public section
namespace TTOrder.FlatPad

open Cslib.Encoding Turing.MultiTapeTM ComputableInPolyTime

variable {K X : Type} [Field K] {e : K ↪ List Bool} {d : X ↪ List Bool}
  {first last : X → Bool} {g : X → Flat.Block K} {t : X → ℕ}

theorem cell_time {x a k : X → ℕ}
    (hf : ComputableInPolyTime first d encBool) (hl : ComputableInPolyTime last d encBool)
    (hg : ComputableInPolyTime g d (Flat.encBlock e)) (hx : ComputableInPolyTime x d encUnary)
    (ha : ComputableInPolyTime a d encUnary) (hk : ComputableInPolyTime k d encUnary) :
    ComputableInPolyTime (fun p => cell (first p) (last p) (g p) (x p) (a p) (k p)) d e := by
  have hm := fst' hg
  have hp := fst' (snd' hg)
  have hq := fst' (snd' (snd' hg))
  have hrow := bool_and' (unary_lt' ha hp) (unary_lt' hk hq)
  have hj := unary_sub' hx hm
  have hleft := bool_or' hf (decide_eq' ha (unary_add' hp hj))
  have hright := bool_or' hl (decide_eq' hk (unary_add' hq hj))
  exact ite' (unary_lt' hx hm) (ite' hrow (Local.coreAt_time hg hx ha hk) (const 0))
    (ite' (bool_and' hleft hright) (const 1) (const 0))

theorem block_time (ht : ComputableInPolyTime t d encUnary)
    (hf : ComputableInPolyTime first d encBool) (hl : ComputableInPolyTime last d encBool)
    (hg : ComputableInPolyTime g d (Flat.encBlock e)) :
    ComputableInPolyTime (fun p => block (t p) (first p) (last p) (g p)) d (Flat.encBlock e) := by
  have hm := unary_add' (fst' hg) ht
  have hp := ite' hf (const 1) (unary_add' (fst' (snd' hg)) ht)
  have hq := ite' hl (const 1) (unary_add' (fst' (snd' (snd' hg))) ht)
  have hi := fst d encUnary
  exact FlatBuild.make_time (f := fun p => cell (first p) (last p) (g p)) hm hp hq
    (fun hx ha hk => cell_time (hf.comp hi) (hl.comp hi) (hg.comp hi) hx ha hk)

theorem run_time {u : X → Flat.Data K} (ht : ComputableInPolyTime t d encUnary)
    (hf : ComputableInPolyTime first d encBool)
    (hu : ComputableInPolyTime u d (Flat.encData e)) :
    ComputableInPolyTime (fun p => run (t p) (first p) (u p)) d (Flat.encData e) := by
  have hp := fst d encUnary
  have hs := snd d encUnary
  have hn := (length_list _).comp hu
  have hstart := bool_and' (hf.comp hp) (decide_eq' hs (const 0))
  have hend := decide_eq' (unary_succ.comp hs) (hn.comp hp)
  exact mapWithInput (f := fun p s => block (t p) (first p && decide (s = 0))
    (decide (s+1 = (u p).length)) ((u p).getD s default)) (range.comp hn)
    (block_time (ht.comp hp) hstart hend (listGetDWithInput (hu.comp hp) hs default))

theorem data_time (e : K ↪ List Bool) :
    ComputableInPolyTime (fun p : ℕ × Flat.Data K => run p.1 true p.2)
      (encProd encUnary (Flat.encData e)) (Flat.encData e) :=
  run_time (fst encUnary (Flat.encData e)) (const true) (snd encUnary (Flat.encData e))

end TTOrder.FlatPad
