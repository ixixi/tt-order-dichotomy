module

public import TTOrderMachine.PartialTime.Product
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership

/-! Apply the partial-cut transition to the current rows. As in the
ordinary cut scan, clipping bounds the retained table at every step. -/

@[expose] public section
namespace TTOrder.Partial

open Cslib.Encoding Turing.MultiTapeTM ComputableInPolyTime Local RawBasis

variable {K X : Type} {j : ℕ} {d : X ↪ List Bool} {e : K ↪ List Bool}

theorem layers_time {u : X → Flat.Data K} {l r : X → List ℕ}
    (hu : ComputableInPolyTime u d (Flat.encData e)) (hl : ComputableInPolyTime l d (encList encUnary))
    (hr : ComputableInPolyTime r d (encList encUnary)) :
    ComputableInPolyTime (fun p => layers (u p) (l p) (r p)) d (encList (encLayer e)) := by
  have hp := fst d encUnary
  have hi := snd d encUnary
  exact mapWithInput (f := fun p i => ((u p).getD i default,decide (i ∈ l p),decide (i ∈ r p)))
    (range.comp ((length_list _).comp hu))
    ((listGetDWithInput (hu.comp hp) hi default).prod
      ((decide_mem (hl.comp hp) hi).prod (decide_mem (hr.comp hp) hi)))

variable [Field K] {t : X → Layer K} {z : X → Symbol K} {v : X → List K} {A : X → Rows K}

theorem act_time (op : Operations e) {k : X → Key j}
    (ht : ComputableInPolyTime t d (encLayer e)) (hz : ComputableInPolyTime z d (encSymbol e))
    (hv : ComputableInPolyTime v d (encList e)) (hk : ComputableInPolyTime k d (encKey j)) :
    ComputableInPolyTime (fun p => act (t p) (z p) (v p) (k p)) d e := by
  have hp := fst d (encList encUnary)
  have hy := snd d (encList encUnary)
  have hn := fst' (snd' (snd' (fst' ht)))
  have hs := (fst' hk).comp hp
  have hprod := productAt_time op (ht.comp hp) (hz.comp hp) hs ((snd' hk).comp hp) hy
  have hr := read_time (hn.comp hp) (hv.comp hp) (hs.prod hy)
  have hterms := mapWithInput (f := fun p y =>
    productAt (t p) (z p) (k p).1 (k p).2 y * read (t p).1.2.2.1 (v p) ((k p).1,y))
    ((tuples_time j).comp hn) (op.mul.comp (hprod.prod hr))
  exact op.sum.comp hterms

theorem push_time (j : ℕ) (op : Operations e)
    (ht : ComputableInPolyTime t d (encLayer e)) (hz : ComputableInPolyTime z d (encSymbol e))
    (hv : ComputableInPolyTime v d (encList e)) :
    ComputableInPolyTime (fun p => push j (t p) (z p) (v p)) d (encList e) := by
  have hp := fst d (encKey j)
  have hk := (keys_time j).comp (fst' (snd' (fst' ht)))
  exact mapWithInput (f := fun p => act (t p) (z p) (v p)) hk
    (act_time op (ht.comp hp) (hz.comp hp) (hv.comp hp) (snd d (encKey j)))

theorem generate_time (S : Finset K) (j : ℕ) (op : Operations e)
    (ht : ComputableInPolyTime t d (encLayer e)) (ha : ComputableInPolyTime A d (encRows e)) :
    ComputableInPolyTime (fun p => generate S j (t p) (A p)) d (encRows e) := by
  have hp := fst d (encSymbol e)
  have hz := snd d (encSymbol e)
  have hq := fst (encProd d (encSymbol e)) (encList e)
  have hv := snd (encProd d (encSymbol e)) (encList e)
  have hf := push_time j op ((ht.comp hp).comp hq) (hz.comp hq) hv
  exact flatMapWithInput (f := fun p z => (A p).map (push j (t p) z))
    ((choices_time S e j).comp (fst' (fst' ht)))
    (mapWithInput (f := fun p : X × Symbol K => push j (t p.1) p.2) (ha.comp hp) hf)

theorem step_time (S : Finset K) (j : ℕ) (op : Operations e) (hr : RankTime e)
    (ht : ComputableInPolyTime t d (encLayer e)) (ha : ComputableInPolyTime A d (encRows e)) :
    ComputableInPolyTime (fun p => step S j (t p) (A p)) d (encRows e) :=
  select_time hr (generate_time S j op ht ha)
    ((length_list _).comp ((keys_time j).comp (fst' (snd' (fst' ht)))))

theorem sweep_time (S : Finset K) (j : ℕ) (op : Operations e) (hr : RankTime e)
    {q : ℕ → ℕ} (hq : ComputableInPolyTime q encUnary encUnary) {n : X → ℕ} {l : X → List (Layer K)}
    (hn : ComputableInPolyTime n d encUnary) (hl : ComputableInPolyTime l d (encList (encLayer e))) :
    ComputableInPolyTime (fun p => sweep S j (clip e j (q (n p)) (n p)) (l p)) d (encRows e) := by
  let f (a : ℕ) (A : Rows K) (t : Layer K) := clip e j (q a) a (step S j t A)
  let henc := encProd encUnary (encRows e)
  have hp := fst henc (encLayer e)
  have ht := snd henc (encLayer e)
  have hstep := step_time S j op hr ht (snd' hp)
  have hf := clip_time j hq (fst' hp) hstep
  have hrev := (listReverse (encLayer e)).comp hl
  have hsize := ((budget_time j hq).comp hn).polyBounded
  have hfold := foldlWith_of_bounded_growth (encA := encLayer e) (step := f)
    hn hrev (const (unitRows K j)) hf hsize
    (fun p A t _ => (clip_bound e j (q (n p)) (n p) (step S j t A)).trans
      (Nat.le_add_left _ _))
  simp only [sweep,List.foldr_eq_foldl_reverse]
  exact hfold

end TTOrder.Partial
