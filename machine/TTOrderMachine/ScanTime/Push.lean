module

public import TTOrderMachine.ScanTime.Guard
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership

/-! Read a dense row in the order of the lifted keys. All lists of
variable-size tuples are enumerated at fixed depth j. -/

@[expose] public section
namespace TTOrder.RawBasis

open Cslib.Encoding Turing.MultiTapeTM ComputableInPolyTime Local

variable {K X : Type} {j m N : ℕ}
  {d : X ↪ List Bool} {e : K ↪ List Bool}

noncomputable abbrev encKey (j : ℕ) :=
  encProd (encFinite (Perm j)) (encList encUnary)

abbrev encTile (e : K ↪ List Bool) := encProd (Flat.encBlock e) encBool

theorem keys_time (j : ℕ) :
    ComputableInPolyTime (keys j) encUnary (encList (encKey j)) := by
  have hp := fst encUnary (encFinite (Perm j))
  have hs := snd encUnary (encFinite (Perm j))
  have hk := fst (encProd encUnary (encFinite (Perm j))) (encList encUnary)
  exact flatMapWithInput (encA := encFinite (Perm j))
    (f := fun p s => (tuples j p).map fun x => (s,x)) (const (perms j))
    (mapWithInput (f := fun t x => (t.2,x)) ((tuples_time j).comp hp)
      ((hs.comp hk).prod (snd' id')))

theorem locate_time {Y : Type} [Inhabited Y] [DecidableEq Y] {f : Y ↪ List Bool}
    {l : X → List Y} {y : X → Y} (hl : ComputableInPolyTime l d (encList f))
    (hy : ComputableInPolyTime y d f) :
    ComputableInPolyTime (fun p => locate (l p) (y p)) d encUnary := by
  have hp := fst d encUnary
  have hi := snd d encUnary
  have hg := listGetDWithInput (hl.comp hp) hi default
  have hh := filterWithInput (test := fun p i => decide ((l p).getD i default = y p))
    (range.comp ((length_list f).comp hl)) (decide_eq' hg (hy.comp hp))
  exact listGetDWithInput hh (const 0) 0

variable [Field K]

theorem read_time {n : X → ℕ} {v : X → List K} {k : X → Key j}
    (hn : ComputableInPolyTime n d encUnary) (hv : ComputableInPolyTime v d (encList e))
    (hk : ComputableInPolyTime k d (encKey j)) :
    ComputableInPolyTime (fun p => read (n p) (v p) (k p)) d e :=
  listGetDWithInput hv (locate_time ((keys_time j).comp hn) hk) 0

theorem advance_time (op : Operations e) {g : X → Flat.Block K} {l : X → Bool}
    {z : X → List ℕ} {v : X → List K} {k : X → Key j}
    (hg : ComputableInPolyTime g d (Flat.encBlock e)) (hl : ComputableInPolyTime l d encBool)
    (hz : ComputableInPolyTime z d (encList encUnary)) (hv : ComputableInPolyTime v d (encList e))
    (hk : ComputableInPolyTime k d (encKey j)) :
    ComputableInPolyTime (fun p => advance (g p) (l p) (z p) (v p) (k p)) d e := by
  have hp := fst d (encList encUnary)
  have hy := snd d (encList encUnary)
  have hn := fst' (snd' (snd' hg))
  have hs := (fst' hk).comp hp
  have hprod := product_time op (hg.comp hp) (hl.comp hp) (hz.comp hp) hs ((snd' hk).comp hp) hy
  have hr := read_time (hn.comp hp) (hv.comp hp) (hs.prod hy)
  have hterms := mapWithInput (f := fun p y =>
    product (g p) (l p) (z p) (k p).1 (k p).2 y * read (g p).2.2.1 (v p) ((k p).1,y))
    ((tuples_time j).comp hn) (op.mul.comp (hprod.prod hr))
  exact op.sum.comp hterms

theorem push_time (j : ℕ) (op : Operations e) {t : X → Tile K} {z : X → List ℕ}
    {v : X → List K} (ht : ComputableInPolyTime t d (encTile e))
    (hz : ComputableInPolyTime z d (encList encUnary)) (hv : ComputableInPolyTime v d (encList e)) :
    ComputableInPolyTime (fun p => push j (t p).1 (t p).2 (z p) (v p)) d (encList e) := by
  have hp := fst d (encKey j)
  have hg := fst' ht
  have hk := (keys_time j).comp (fst' (snd' hg))
  exact mapWithInput (f := fun p => advance (t p).1 (t p).2 (z p) (v p)) hk
    (advance_time op (hg.comp hp) ((snd' ht).comp hp) (hz.comp hp) (hv.comp hp)
      (snd d (encKey j)))

theorem extend_time (j : ℕ) (op : Operations e) {t : X → Tile K} {A : X → Rows K}
    (ht : ComputableInPolyTime t d (encTile e)) (hA : ComputableInPolyTime A d (encRows e)) :
    ComputableInPolyTime (fun p => extend j (t p) (A p)) d (encRows e) := by
  have hp := fst d (encList encUnary)
  have hz := snd d (encList encUnary)
  have hq := fst (encProd d (encList encUnary)) (encList e)
  have hv := snd (encProd d (encList encUnary)) (encList e)
  have hf := push_time j op ((ht.comp hp).comp hq) (hz.comp hq) hv
  exact flatMapWithInput
    (f := fun p z => (A p).map (push j (t p).1 (t p).2 z))
    ((tuples_time j).comp (fst' (fst' ht)))
    (mapWithInput (f := fun (p : X × List ℕ) => push j (t p.1).1 (t p.1).2 p.2)
      (hA.comp hp) hf)

theorem step_time (j : ℕ) (op : Operations e) (hr : RankTime e)
    {t : X → Tile K} {A : X → Rows K}
    (ht : ComputableInPolyTime t d (encTile e)) (hA : ComputableInPolyTime A d (encRows e)) :
    ComputableInPolyTime (fun p => step j (t p) (A p)) d (encRows e) :=
  select_time hr (extend_time j op ht hA)
    ((length_list _).comp ((keys_time j).comp (fst' (snd' (fst' ht)))))

end TTOrder.RawBasis
