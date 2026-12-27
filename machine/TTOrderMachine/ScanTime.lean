module

public import TTOrderMachine.Basis
public import TTOrderMachine.ScanTime.Push
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership

/-! Deterministic scans over arbitrary inputs. The retained table is
clipped after each step, so every intermediate representation has
polynomial length even when the declared bound is unrelated to the
data. For legitimate tables the guard lemmas show that nothing changes. -/

@[expose] public section
namespace TTOrder.RawBasis

open Cslib.Encoding Turing.MultiTapeTM ComputableInPolyTime Local

variable {K X : Type} {j m N : ℕ}
  {d : X ↪ List Bool} {e : K ↪ List Bool}

theorem tiles_time {u : X → Flat.Data K} {s : X → List ℕ}
    (hu : ComputableInPolyTime u d (Flat.encData e)) (hs : ComputableInPolyTime s d (encList encUnary)) :
    ComputableInPolyTime (fun p => tiles (u p) (s p)) d (encList (encTile e)) := by
  have hp := fst d encUnary
  have hi := snd d encUnary
  exact mapWithInput (f := fun p i => ((u p).getD i default,decide (i ∈ s p)))
    (range.comp ((length_list _).comp hu))
    ((listGetDWithInput (hu.comp hp) hi default).prod (decide_mem (hs.comp hp) hi))

variable [Field K]

theorem scan_time (j : ℕ) (op : Operations e) (hr : RankTime e) {q : ℕ → ℕ}
    (hq : ComputableInPolyTime q encUnary encUnary) {n : X → ℕ} {l : X → List (Tile K)}
    (hn : ComputableInPolyTime n d encUnary) (hl : ComputableInPolyTime l d (encList (encTile e))) :
    ComputableInPolyTime (fun p => scan j (clip e j (q (n p)) (n p)) (l p)) d (encRows e) := by
  let f (a : ℕ) (A : Rows K) (t : Tile K) := clip e j (q a) a (step j t A)
  let henc := encProd encUnary (encRows e)
  have hp := fst henc (encTile e)
  have ht := snd henc (encTile e)
  have hstep := step_time j op hr ht (snd' hp)
  have hf := clip_time j hq (fst' hp) hstep
  have hrev := (listReverse (encTile e)).comp hl
  have hsize := ((budget_time j hq).comp hn).polyBounded
  have hfold := foldlWith_of_bounded_growth (encA := encTile e) (step := f)
    hn hrev (const (unitRows K j)) hf hsize
    (fun p A t _ => (clip_bound e j (q (n p)) (n p) (step j t A)).trans
      (Nat.le_add_left _ _))
  simp only [scan,List.foldr_eq_foldl_reverse]
  exact hfold

theorem signSum_time (j : ℕ) (op : Operations e) {v : X → List K}
    (hv : ComputableInPolyTime v d (encList e)) :
    ComputableInPolyTime (fun p => signSum j (v p)) d e := by
  let f (p : X) (s : Perm j) :=
    (↑(↑(Equiv.Perm.sign s) : ℤ) : K) * read 1 (v p) (s,List.replicate j 0)
  have h : ComputableInPolyTime (fun p => (perms j).map (f p)) d (encList e) := by
    refine mapConst _ (f := f) ?_
    intro s _
    have hk : ComputableInPolyTime (fun _ : X => (s,List.replicate j 0)) d (encKey j) :=
      const _
    exact op.mul.comp ((const (↑(↑(Equiv.Perm.sign s) : ℤ) : K)).prod
      (read_time (const 1) hv hk))
  exact op.sum.comp h

variable [DecidableEq K]

theorem passes_time (j : ℕ) (op : Operations e) (hr : RankTime e) {q : ℕ → ℕ}
    (hq : ComputableInPolyTime q encUnary encUnary) :
    ComputableInPolyTime (fun p : ℕ × Flat.Data K × List ℕ =>
        passes j (clip e j (q p.1) p.1) p.2.1 p.2.2)
      (encProd encUnary (encProd (Flat.encData e) (encList encUnary))) encBool := by
  let henc := encProd (Flat.encData e) (encList encUnary)
  have hn := fst encUnary henc
  have hp := snd encUnary henc
  have hl := tiles_time (fst' hp) (snd' hp)
  have hscan := scan_time j op hr hq hn hl
  have hv := snd (encProd encUnary henc) (encList e)
  exact allWithInput (test := fun _ v => decide (signSum j v = 0)) hscan
    (decide_eq' (signSum_time j op hv) (const 0))

theorem finite_passes_time (K : Type) [Field K] [Fintype K] [DecidableEq K] (j : ℕ) :
    ComputableInPolyTime (fun p : ℕ × Flat.Data K × List ℕ =>
        passes j (clip (encFinite K) j (Nat.card K) p.1) p.2.1 p.2.2)
      (encProd encUnary (encProd (Flat.encData (encFinite K)) (encList encUnary))) encBool :=
  passes_time j (finite_operations K) (finite_rank_time K) (q := fun _ => Nat.card K) (const _)

theorem rational_passes_time (j : ℕ) :
    ComputableInPolyTime (fun p : ℕ × Flat.Data ℚ × List ℕ =>
        passes j (clip encRat j (bits j p.1) p.1) p.2.1 p.2.2)
      (encProd encUnary (encProd (Flat.encData encRat) (encList encUnary))) encBool :=
  passes_time j rational_operations rational_rank_time (bits_time j)

end TTOrder.RawBasis
