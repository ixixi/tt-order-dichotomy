module

public import TTOrderMachine.FlatPivot.Guard
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain

/-! Rank comparisons operate on the row projection. Selected
indices keep their original labels through every step. -/

@[expose] public section
namespace TTOrder.FlatPivot

open Cslib.Encoding Turing.MultiTapeTM ComputableInPolyTime RawBasis Partial

variable {K X : Type} {d : X ↪ List Bool} {e : K ↪ List Bool}

theorem pos_time {u : X → Raw K} {i a : X → ℕ}
    (hu : ComputableInPolyTime u d (encRaw e))
    (hi : ComputableInPolyTime i d encUnary) (ha : ComputableInPolyTime a d encUnary) :
    ComputableInPolyTime (fun p => pos (u p) (i p) (a p)) d encUnary :=
  listGetDWithInput (fst' (listGetDWithInput hu hi default)) ha 0

variable [Field K] {A : X → Pool K} {t : X → Layer K}

theorem weight_time (j : ℕ) (op : Local.Operations e) {u : X → Raw K} {i k : X → ℕ}
    (hu : ComputableInPolyTime u d (encRaw e)) (hi : ComputableInPolyTime i d encUnary)
    (hk : ComputableInPolyTime k d encUnary) :
    ComputableInPolyTime (fun p => weight j (u p) (i p) (k p)) d e :=
  probe_time j op (const (false,false)) (listGetDWithInput hu hi default) (const 0) (const 0) hk

theorem candidates_time (S : Finset K) (j : ℕ) (op : Local.Operations e)
    (ht : ComputableInPolyTime t d (encLayer e)) (ha : ComputableInPolyTime A d (encPool e)) :
    ComputableInPolyTime (fun p => candidates S j (t p) (A p)) d (encPool e) := by
  have hp := fst d (encSymbol e)
  have hz := snd d (encSymbol e)
  have hq := fst (encProd d (encSymbol e)) (encItem e)
  have hv := snd (encProd d (encSymbol e)) (encItem e)
  have hf := Partial.push_time j op ((ht.comp hp).comp hq) (hz.comp hq) (fst' hv)
  have hl := (cons (encSymbol e)).comp ((hz.comp hq).prod (snd' hv))
  let f (p : X) (z : Symbol K) (a : List K × Raw K) := (Partial.push j (t p) z a.1,z::a.2)
  exact flatMapWithInput (f := fun p z => (A p).map (f p z))
    ((choices_time S e j).comp (fst' (fst' ht)))
    (mapWithInput (f := fun p : X × Symbol K => f p.1 p.2) (ha.comp hp) (hf.prod hl))

theorem retain_time (hr : RankTime e) {n : X → ℕ}
    (hn : ComputableInPolyTime n d encUnary) (ha : ComputableInPolyTime A d (encPool e)) :
    ComputableInPolyTime (fun x => retain (n x) (A x)) d (encPool e) := by
  unfold RankTime at hr
  have hb := mapWithInput (f := fun _ (a : List K × Raw K) => a.1) ha (fst' (snd' id'))
  have hp := fst d encUnary
  have hi := snd d encUnary
  have h₁ := hr.comp ((listTakeWithInput (hb.comp hp) hi).prod (hn.comp hp))
  have h₂ := hr.comp ((listTakeWithInput (hb.comp hp) (unary_succ.comp hi)).prod (hn.comp hp))
  have h := filterWithInput (test := fun x i => raises ((A x).map Prod.fst) (n x) i)
    (range.comp ((length_list _).comp ha)) (unary_lt' h₁ h₂)
  exact mapWithInput (f := fun x i => (A x).getD i ([],[])) h
    (listGetDWithInput (ha.comp hp) hi ([],[]))

theorem update_time (S : Finset K) (j : ℕ) (op : Local.Operations e) (hr : RankTime e)
    (ht : ComputableInPolyTime t d (encLayer e)) (ha : ComputableInPolyTime A d (encPool e)) :
    ComputableInPolyTime (fun x => update S j (t x) (A x)) d (encPool e) :=
  retain_time hr ((length_list _).comp ((keys_time j).comp (fst' (snd' (fst' ht)))))
    (candidates_time S j op ht ha)

theorem travel_time (S : Finset K) (j : ℕ) (op : Local.Operations e) (hr : RankTime e) {q : ℕ → ℕ}
    (hq : ComputableInPolyTime q encUnary encUnary) {n : X → ℕ} {l : X → List (Layer K)}
    (hn : ComputableInPolyTime n d encUnary) (hl : ComputableInPolyTime l d (encList (encLayer e))) :
    ComputableInPolyTime (fun p => travel S j (keep S e j (q (n p)) (n p)) (l p)) d (encPool e) := by
  let f (N : ℕ) (B : Pool K) (a : Layer K) := keep S e j (q N) N (update S j a B)
  let henc := encProd encUnary (encPool e)
  have hp := fst henc (encLayer e)
  have ht := snd henc (encLayer e)
  have hf := keep_time S j hq (fst' hp) (update_time S j op hr ht (snd' hp))
  have hrev := (listReverse (encLayer e)).comp hl
  have hs := ((limit_time S e j hq).comp hn).polyBounded
  have hfold := foldlWith_of_bounded_growth (encA := encLayer e) (step := f)
    hn hrev (const (beginAt K j)) hf hs
    (fun p B a _ => (keep_bound S e j (q (n p)) (n p) (update S j a B)).trans
      (Nat.le_add_left _ _))
  simp only [travel,List.foldr_eq_foldl_reverse]
  exact hfold

theorem witness_time [DecidableEq K] (S : Finset K) (j : ℕ) (op : Local.Operations e) (hr : RankTime e)
    {q : ℕ → ℕ} (hq : ComputableInPolyTime q encUnary encUnary) :
    ComputableInPolyTime (fun p : ℕ × Flat.Data K × List ℕ × List ℕ =>
      witness S j (keep S e j (q p.1) p.1) p.2.1 p.2.2.1 p.2.2.2)
      (Partial.encInput e) (encRaw e) := by
  have h : ComputableInPolyTime (fun p => p) (Partial.encInput e) (Partial.encInput e) := id'
  have hp := snd' h
  have hl := layers_time (fst' hp) (fst' (snd' hp)) (snd' (snd' hp))
  have ht := travel_time S j op hr hq (fst' h) hl
  have ha := snd (Partial.encInput e) (encItem e)
  have hs := signSum_time j op (fst' ha)
  have hf := filterWithInput (test := fun _ (a : List K × Raw K) =>
    !(decide (signSum j a.1 = 0))) ht (bool_not.comp (decide_eq' hs (const 0)))
  have hm := mapWithInput (f := fun _ (a : List K × Raw K) => a.2) hf (snd' (snd' id'))
  exact listGetDWithInput hm (const 0) []

end TTOrder.FlatPivot
