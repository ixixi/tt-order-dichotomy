module

public import TTOrder.Cost.FlatChannels
public import TTOrderMachine.FlatPivot
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership

/-! A single update generates rows for each physical coordinate,
then retains those increasing the prefix rank. -/

@[expose] public section
namespace TTOrder.FlatChannels

open Cslib.Encoding Turing.MultiTapeTM ComputableInPolyTime Local RawBasis

variable {K X : Type} {d : X ↪ List Bool} {e : K ↪ List Bool}

abbrev encLayer (e : K ↪ List Bool) := encProd (Flat.encBlock e)
  (encProd (encProd encBool encBool) (encProd encBool (Partial.encSymbol e)))

abbrev encKey := encProd (encProd encUnary encUnary) encUnary

theorem keys_time (j : ℕ) : ComputableInPolyTime (keys j) encUnary (encList encKey) := by
  let ec := encProd encUnary encUnary
  have hp := fst encUnary ec
  have hs := snd encUnary ec
  have hk := fst (encProd encUnary ec) encUnary
  exact flatMapWithInput (encA := ec)
    (f := fun p s => (List.range p).map fun r => (s,r))
    (const ((List.range j) ×ˢ (List.range j)))
    (mapWithInput (f := fun t r => (t.2,r)) (range.comp hp)
      ((hs.comp hk).prod (snd' id')))

theorem layers_time {u : X → Flat.Data K} {l r b : X → List ℕ} {z : X → FlatPivot.Raw K}
    (hu : ComputableInPolyTime u d (Flat.encData e)) (hl : ComputableInPolyTime l d (encList encUnary))
    (hr : ComputableInPolyTime r d (encList encUnary)) (hb : ComputableInPolyTime b d (encList encUnary))
    (hz : ComputableInPolyTime z d (FlatPivot.encRaw e)) :
    ComputableInPolyTime (fun p => layers (u p) (l p) (r p) (b p) (z p)) d (encList (encLayer e)) := by
  have hp := fst d encUnary
  have hi := snd d encUnary
  exact mapWithInput (f := fun p i => ((u p).getD i default,
    (decide (i ∈ l p),decide (i ∈ r p)),decide (i ∈ b p),(z p).getD i default))
    (range.comp ((length_list _).comp hu))
    ((listGetDWithInput (hu.comp hp) hi default).prod
      (((decide_mem (hl.comp hp) hi).prod (decide_mem (hr.comp hp) hi)).prod
        ((decide_mem (hb.comp hp) hi).prod (listGetDWithInput (hz.comp hp) hi default))))

variable [Field K] {t : X → Layer K} {x : X → ℕ} {v : X → List K} {A : X → Rows K}

theorem probe_time (j : ℕ) (op : Operations e) {a b k : X → ℕ}
    (ht : ComputableInPolyTime t d (encLayer e)) (hx : ComputableInPolyTime x d encUnary)
    (ha : ComputableInPolyTime a d encUnary) (hb : ComputableInPolyTime b d encUnary)
    (hk : ComputableInPolyTime k d encUnary) :
    ComputableInPolyTime (fun p => probe j (t p).2.1 (t p).2.2.1 (t p).2.2.2
      (x p) (a p) (b p) (k p)) d e := by
  have hm := fst' (snd' ht)
  have hz := snd' (snd' (snd' ht))
  have test := bool_and' (bool_and' (bool_not.comp (fst' hm)) (bool_not.comp (snd' hm)))
    (fst' (snd' (snd' ht)))
  exact ite' test (ite' (decide_eq' hk hx) (const 1) (const 0))
    (Partial.probe_time j op hm hz ha hb hk)

theorem factor_time (j : ℕ) (op : Operations e) {a b i r : X → ℕ}
    (ht : ComputableInPolyTime t d (encLayer e)) (hx : ComputableInPolyTime x d encUnary)
    (ha : ComputableInPolyTime a d encUnary) (hb : ComputableInPolyTime b d encUnary)
    (hi : ComputableInPolyTime i d encUnary) (hr : ComputableInPolyTime r d encUnary) :
    ComputableInPolyTime (fun p => factor j (t p) (x p) (a p) (b p) (i p) (r p)) d e := by
  have hp := fst d encUnary
  have hk := snd d encUnary
  have hw := probe_time j op (ht.comp hp) (hx.comp hp) (ha.comp hp) (hb.comp hp) hk
  have hc := coreAt_time ((fst' ht).comp hp) hk (hi.comp hp) (hr.comp hp)
  exact op.sum.comp (mapWithInput (f := fun p k =>
    probe j (t p).2.1 (t p).2.2.1 (t p).2.2.2 (x p) (a p) (b p) k * coreAt (t p).1 k (i p) (r p))
    (range.comp (fst' (fst' ht))) (op.mul.comp (hw.prod hc)))

theorem act_time (j : ℕ) (op : Operations e) {k : X → Key}
    (ht : ComputableInPolyTime t d (encLayer e)) (hx : ComputableInPolyTime x d encUnary)
    (hv : ComputableInPolyTime v d (encList e)) (hk : ComputableInPolyTime k d encKey) :
    ComputableInPolyTime (fun p => act j (t p) (x p) (v p) (k p)) d e := by
  have hp := fst d encUnary
  have hr := snd d encUnary
  have hn := fst' (snd' (snd' (fst' ht)))
  have hs := (fst' hk).comp hp
  have hf := factor_time j op (ht.comp hp) (hx.comp hp) (fst' hs) (snd' hs) ((snd' hk).comp hp) hr
  have hread := listGetDWithInput (hv.comp hp)
    (locate_time ((keys_time j).comp (hn.comp hp)) (hs.prod hr)) 0
  have hterms := mapWithInput (f := fun p r =>
    factor j (t p) (x p) (k p).1.1 (k p).1.2 (k p).2 r * read j (t p).1.2.2.1 (v p) ((k p).1,r))
    (range.comp hn) (op.mul.comp (hf.prod hread))
  exact op.sum.comp hterms

theorem push_time (j : ℕ) (op : Operations e)
    (ht : ComputableInPolyTime t d (encLayer e)) (hx : ComputableInPolyTime x d encUnary)
    (hv : ComputableInPolyTime v d (encList e)) :
    ComputableInPolyTime (fun p => push j (t p) (x p) (v p)) d (encList e) := by
  have hp := fst d encKey
  have hk := (keys_time j).comp (fst' (snd' (fst' ht)))
  exact mapWithInput (f := fun p => act j (t p) (x p) (v p)) hk
    (act_time j op (ht.comp hp) (hx.comp hp) (hv.comp hp) (snd d encKey))

theorem generate_time (j : ℕ) (op : Operations e)
    (ht : ComputableInPolyTime t d (encLayer e)) (ha : ComputableInPolyTime A d (encRows e)) :
    ComputableInPolyTime (fun p => generate j (t p) (A p)) d (encRows e) := by
  have hp := fst d encUnary
  have hx := snd d encUnary
  have hq := fst (encProd d encUnary) (encList e)
  have hv := snd (encProd d encUnary) (encList e)
  have hf := push_time j op ((ht.comp hp).comp hq) (hx.comp hq) hv
  exact flatMapWithInput (f := fun p x => (A p).map (push j (t p) x))
    (range.comp (fst' (fst' ht)))
    (mapWithInput (f := fun p : X × ℕ => push j (t p.1) p.2) (ha.comp hp) hf)

theorem step_time (j : ℕ) (op : Operations e) (hr : RankTime e)
    (ht : ComputableInPolyTime t d (encLayer e)) (ha : ComputableInPolyTime A d (encRows e)) :
    ComputableInPolyTime (fun p => step j (t p) (A p)) d (encRows e) :=
  select_time hr (generate_time j op ht ha)
    ((length_list _).comp ((keys_time j).comp (fst' (snd' (fst' ht)))))

end TTOrder.FlatChannels
