module

public import TTOrderMachine.TraceTime.Guard
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain

/-! A multi-tape implementation of the labelled sweep. The rank
comparisons inspect the dense rows. Selecting the same indices in the
list of pairs keeps the corresponding assignments. -/

@[expose] public section
namespace TTOrder.Labelled

open Cslib.Encoding Turing.MultiTapeTM ComputableInPolyTime Local RawBasis

variable {K X : Type} {j m N : ℕ} {d : X ↪ List Bool} {e : K ↪ List Bool}

variable [Field K] {A : X → Pool K} {t : X → Tile K}

theorem candidates_time (j : ℕ) (op : Operations e)
    (ht : ComputableInPolyTime t d (encTile e)) (hA : ComputableInPolyTime A d (encPool e)) :
    ComputableInPolyTime (fun p => candidates j (t p) (A p)) d (encPool e) := by
  have hp := fst d (encList encUnary)
  have hz := snd d (encList encUnary)
  have hq := fst (encProd d (encList encUnary)) (encItem e)
  have ha := snd (encProd d (encList encUnary)) (encItem e)
  have hv := push_time j op ((ht.comp hp).comp hq) (hz.comp hq) (fst' ha)
  have hl := (cons (encList encUnary)).comp ((hz.comp hq).prod (snd' ha))
  let f (p : X) (z : List ℕ) (a : List K × Label) :=
    (push j (t p).1 (t p).2 z a.1,z :: a.2)
  exact flatMapWithInput (f := fun p z => (A p).map (f p z))
    ((tuples_time j).comp (fst' (fst' ht)))
    (mapWithInput (f := fun (q : X × List ℕ) => f q.1 q.2) (hA.comp hp) (hv.prod hl))

theorem retain_time (hr : RankTime e) {n : X → ℕ}
    (hn : ComputableInPolyTime n d encUnary) (ha : ComputableInPolyTime A d (encPool e)) :
    ComputableInPolyTime (fun x => retain (n x) (A x)) d (encPool e) := by
  unfold RankTime at hr
  have hb := mapWithInput (f := fun _ (a : List K × Label) => a.1) ha (fst' (snd' id'))
  have hp := fst d encUnary
  have hi := snd d encUnary
  have h₁ := hr.comp ((listTakeWithInput (hb.comp hp) hi).prod (hn.comp hp))
  have h₂ := hr.comp ((listTakeWithInput (hb.comp hp) (unary_succ.comp hi)).prod (hn.comp hp))
  have h := filterWithInput (test := fun x i => raises ((A x).map Prod.fst) (n x) i)
    (range.comp ((length_list _).comp ha)) (unary_lt' h₁ h₂)
  exact mapWithInput (f := fun x i => (A x).getD i ([],[])) h
    (listGetDWithInput (ha.comp hp) hi ([],[]))

theorem update_time (j : ℕ) (op : Operations e) (hr : RankTime e)
    (ht : ComputableInPolyTime t d (encTile e)) (ha : ComputableInPolyTime A d (encPool e)) :
    ComputableInPolyTime (fun x => update j (t x) (A x)) d (encPool e) :=
  retain_time hr ((length_list _).comp ((keys_time j).comp (fst' (snd' (fst' ht)))))
    (candidates_time j op ht ha)

theorem travel_time (j : ℕ) (op : Operations e) (hr : RankTime e) {q : ℕ → ℕ}
    (hq : ComputableInPolyTime q encUnary encUnary) {n : X → ℕ} {l : X → List (Tile K)}
    (hn : ComputableInPolyTime n d encUnary) (hl : ComputableInPolyTime l d (encList (encTile e))) :
    ComputableInPolyTime (fun p => travel j (keep e j (q (n p)) (n p)) (l p)) d (encPool e) := by
  let f (N : ℕ) (B : Pool K) (a : Tile K) := keep e j (q N) N (update j a B)
  let henc := encProd encUnary (encPool e)
  have hp := fst henc (encTile e)
  have ht := snd henc (encTile e)
  have hf := keep_time j hq (fst' hp) (update_time j op hr ht (snd' hp))
  have hrev := (listReverse (encTile e)).comp hl
  have hs := ((allowance_time j hq).comp hn).polyBounded
  have hfold := foldlWith_of_bounded_growth (encA := encTile e) (step := f)
    hn hrev (const (beginAt K j)) hf hs
    (fun p B a _ => (keep_bound e j (q (n p)) (n p) (update j a B)).trans
      (Nat.le_add_left _ _))
  simp only [travel,List.foldr_eq_foldl_reverse]
  exact hfold

variable [DecidableEq K]

theorem witness_time (j : ℕ) (op : Operations e) (hr : RankTime e) {q : ℕ → ℕ}
    (hq : ComputableInPolyTime q encUnary encUnary) :
    ComputableInPolyTime (fun p : ℕ × Flat.Data K × List ℕ =>
      witness j (keep e j (q p.1) p.1) p.2.1 p.2.2)
      (encProd encUnary (encProd (Flat.encData e) (encList encUnary))) encLabel := by
  let henc := encProd (Flat.encData e) (encList encUnary)
  have hn := fst encUnary henc
  have hp := snd encUnary henc
  have hl := tiles_time (fst' hp) (snd' hp)
  have ht := travel_time j op hr hq hn hl
  have ha := snd (encProd encUnary henc) (encItem e)
  have hs := signSum_time j op (fst' ha)
  have hf := filterWithInput (test := fun _ (a : List K × Label) =>
    !(decide (signSum j a.1 = 0))) ht (bool_not.comp (decide_eq' hs (const 0)))
  have hm := mapWithInput (f := fun _ (a : List K × Label) => a.2) hf (snd' (snd' id'))
  exact listGetDWithInput hm (const 0) []

theorem finite_witness_time (K : Type) [Field K] [Fintype K] [DecidableEq K] (j : ℕ) :
    ComputableInPolyTime (fun p : ℕ × Flat.Data K × List ℕ =>
      witness j (keep (encFinite K) j (Nat.card K) p.1) p.2.1 p.2.2)
      (encProd encUnary (encProd (Flat.encData (encFinite K)) (encList encUnary))) encLabel :=
  witness_time j (finite_operations K) (finite_rank_time K) (q := fun _ => Nat.card K) (const _)

theorem rational_witness_time (j : ℕ) :
    ComputableInPolyTime (fun p : ℕ × Flat.Data ℚ × List ℕ =>
      witness j (keep encRat j (bits j p.1) p.1) p.2.1 p.2.2)
      (encProd encUnary (encProd (Flat.encData encRat) (encList encUnary))) encLabel :=
  witness_time j rational_operations rational_rank_time (bits_time j)

end TTOrder.Labelled
