module

public import TTOrder.Cost.FlatBuild.Lookup
public import TTOrderMachine.TraceTime
import TTOrder.Cost.Height.Input
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain

/-! Find the largest nonzero minor up to a fixed size. A failed
rank bound supplies the size for the labelled sweep. A cut of rank
zero uses one empty tuple for each input axis. -/

@[expose] public section
namespace TTOrder.FlatBuild

open Encoding Cslib.Encoding Turing.MultiTapeTM ComputableInPolyTime
open Local Fixed RawBasis Labelled

variable {K : Type} [Field K] [DecidableEq K] {e : K ↪ List Bool}
  {c : Code K} {s : Encoding.Bits} {X : Input K}

noncomputable def descend (e : K ↪ List Bool) (q : ℕ → ℕ → ℕ) :
    ℕ → ℕ → Flat.Data K → Finder
  | 0, _, u, _ => (0,List.replicate u.length [])
  | b+1, N, u, p =>
    if passes (b+1) (clip e (b+1) (q (b+1) N) N) u p then descend e q b N u p
    else (b+1,witness (b+1) (keep e (b+1) (q (b+1) N) N) u p)

theorem descend_time (b : ℕ) (op : Operations e) (hr : RankTime e) {q : ℕ → ℕ → ℕ}
    (hq : ∀ j, ComputableInPolyTime (q j) encUnary encUnary) :
    ComputableInPolyTime (fun p : ℕ × Flat.Data K × Path => descend e q b p.1 p.2.1 p.2.2)
      (encProd encUnary (encProd (Flat.encData e) (encList encUnary)))
      (encProd encUnary encLabel) := by
  induction b with
  | zero =>
    have hu := fst' (snd encUnary (encProd (Flat.encData e) (encList encUnary)))
    exact (const 0).prod (replicate ((length_list _).comp hu) (const []))
  | succ b ih =>
    exact ite' (passes_time (b+1) op hr (hq (b+1))) ih
      ((const (b+1)).prod (witness_time (b+1) op hr (hq (b+1))))

theorem descend_spec (r : Reader c) (b : ℕ) (hx : Input.decode r s = some X)
    {q : ℕ → ℕ → ℕ} {P : ℕ → K → Prop}
    (hs : ∀ j l, Throughout (P j) (side X.d l) j X.train)
    (hl : ∀ j x, P j x → (e x).length ≤ q j s.length) :
    Finds X.eval b (descend e q b s.length (Flat.data X.train)) := by
  have hw (t : ℕ) (ht : t ≤ (List.finRange X.d).length) :=
    ((Input.read_bounds r hx).2.2.2.1 t (by simpa using ht)).2
  induction b with
  | zero =>
    intro l
    rw [descend]
    refine ⟨by simp,fun _ i => Fin.elim0 i,?_,?_⟩
    · simp [label,key,Flat.length,List.map_const']
    · simp
  | succ b ih =>
    intro l
    have hp := passes_iff X l b (hs (b+1) l) hw
      (guard := clip e (b+1) (q (b+1) s.length) s.length)
      (fun _ ha hv hz => clip_eq ha hv fun v h x hx => hl _ x (hz v h x hx))
    by_cases h : cutRank X.eval (side X.d l) ≤ b
    · rw [descend,ite_eq_left (hp.mpr h)]
      obtain ⟨hi,hu⟩ := ih l
      exact ⟨hi.trans ((min_eq_left h).trans (min_eq_left (Nat.le_succ_of_le h)).symm),hu⟩
    · rw [descend,ite_eq_right (mt hp.mp h)]
      have hle := Nat.lt_of_not_ge h
      exact ⟨(min_eq_right hle).symm,witness_eq r hx l (hs (b+1) l) (keep_guard (hl _)) hle⟩

noncomputable def rationalFind (b N : ℕ) (u : Flat.Data ℚ) (s : Path) : Mark :=
  descend encRat bits b N u s

theorem rationalFind_time (b : ℕ) :
    ComputableInPolyTime (fun p : ℕ × Flat.Data ℚ × Path => rationalFind b p.1 p.2.1 p.2.2)
      (encProd encUnary (encProd (Flat.encData encRat) (encList encUnary)))
      (encProd encUnary encLabel) :=
  descend_time b rational_operations rational_rank_time (q := bits) bits_time

theorem rationalFind_spec (b : ℕ) {s : Encoding.Bits} {X : Input ℚ}
    (hx : Input.decode ratReader s = some X) :
    Finds X.eval b (rationalFind b s.length (Flat.data X.train)) := by
  have hw (t : ℕ) (ht : t ≤ (List.finRange X.d).length) :=
    ((Input.read_bounds ratReader hx).2.2.2.1 t (by simpa using ht)).2
  exact descend_spec ratReader b hx (e := encRat) (P := fun j => Small j s.length) (q := bits)
    (fun _ _ => throughout_rational _ _ (Height.input_bounds hx) hw)
    (fun _ x h => (Flat.encRat_le_word x).trans h)

noncomputable def finiteFind (K : Type) [Field K] [Finite K] [DecidableEq K]
    (b N : ℕ) (u : Flat.Data K) (s : Path) : Mark :=
  descend (encFinite K) (fun _ _ => Nat.card K) b N u s

theorem finiteFind_time (K : Type) [Field K] [Fintype K] [DecidableEq K] (b : ℕ) :
    ComputableInPolyTime (fun p : ℕ × Flat.Data K × Path => finiteFind K b p.1 p.2.1 p.2.2)
      (encProd encUnary (encProd (Flat.encData (encFinite K)) (encList encUnary)))
      (encProd encUnary encLabel) :=
  descend_time b (finite_operations K) (finite_rank_time K) (q := fun _ _ => Nat.card K)
    (fun _ => const _)

theorem finiteFind_spec [Finite K] (r : Reader c) (b : ℕ) (hx : Input.decode r s = some X) :
    Finds X.eval b (finiteFind K b s.length (Flat.data X.train)) :=
  descend_spec r b hx (e := encFinite K) (P := fun _ _ => True) (q := fun _ _ => Nat.card K)
    (fun _ _ => throughout_trivial _ _ _ (fun _ => trivial))
    (fun _ x _ => (length_encFinite_lt x).le)

end TTOrder.FlatBuild
