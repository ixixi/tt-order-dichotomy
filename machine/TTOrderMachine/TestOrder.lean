module

public import TTOrderMachine.Parsing
public import TTOrderMachine.ScanTime
public import TTOrderMachine.General
public import TTOrder.Cost.RawBasis.Order
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat

/-! Deterministic testing of a proposed axis order. No table is supplied
with the permutation. Width one needs no permutation either. -/

@[expose] public section
namespace TTOrder.RawBasis

open Encoding Cslib.Encoding Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
variable {K X : Type} [Field K] [DecidableEq K] {c : Code K} {b : ℕ}
  {e : K ↪ Encoding.Bits} {d : X ↪ Encoding.Bits}

structure Test (r : Reader c) (b : ℕ) (e : K ↪ Encoding.Bits) where
  letter : Parsing.Letter c
  fast : Parsing.Fast letter e
  guard : ℕ → Rows K → Rows K
  fast_scan : ComputableInPolyTime (fun p : ℕ × Flat.Data K × List ℕ =>
      passes (b+1) (guard p.1) p.2.1 p.2.2)
    (encProd encUnary (encProd (Flat.encData e) (encList encUnary))) encBool
  correct : ∀ {s : Encoding.Bits} {u : Input K}, Input.decode r s = some u → ∀ l : List ℕ,
    passes (b+1) (guard s.length) (Flat.data u.train) l = true ↔ cutRank u.eval (side u.d l) ≤ b

noncomputable def testQ (b : ℕ) : Test ratReader b encRat where
  letter := Parsing.rational
  fast := Parsing.rational_fast
  guard := fun N => clip encRat (b+1) (Local.bits (b+1) N) N
  fast_scan := rational_passes_time _
  correct := by
    intro s X hx l
    have hw (t : ℕ) (ht : t ≤ (List.finRange X.d).length) :=
      ((Input.read_bounds ratReader hx).2.2.2.1 t (by simpa using ht)).2
    exact passes_iff X l b
      (Local.throughout_rational _ _ (Height.input_bounds hx) hw) hw
      (fun _ ha hv hz => rational_clip ha hv hz)

noncomputable def testF [Fintype K] (r : Reader c) (b : ℕ) : Test r b (encFinite K) where
  letter := Parsing.finite r
  fast := Parsing.finite_fast r
  guard := fun N => clip (encFinite K) (b+1) (Nat.card K) N
  fast_scan := finite_passes_time _ _
  correct := by
    intro s X hx l
    have hw (t : ℕ) (ht : t ≤ (List.finRange X.d).length) :=
      ((Input.read_bounds r hx).2.2.2.1 t (by simpa using ht)).2
    exact passes_iff X l b
      (Local.throughout_trivial _ _ (fun _ => True) (fun _ => trivial)) hw
      (fun _ ha hv _ => finite_clip ha hv)

variable {r : Reader c}

theorem Test.time (T : Test r b e) {s : X → Encoding.Bits} {p : X → List ℕ}
    (hs : ComputableInPolyTime s d encBits) (hp : ComputableInPolyTime p d (encList encUnary)) :
    ComputableInPolyTime (fun x => order b (T.guard (s x).length)
      (Parsing.candidate T.letter (s x)) (p x)) d encBool := by
  have hu := (Parsing.candidate_time T.fast).comp hs
  have hv := Fixed.valid_time.comp (((length_list _).comp hu).prod hp)
  have hn := (length_bits.comp hs).comp (fst d encUnary)
  have hpre := listTakeWithInput (hp.comp (fst d encUnary)) (snd d encUnary)
  have ha := T.fast_scan.comp (hn.prod ((hu.comp (fst d encUnary)).prod hpre))
  exact bool_and' hv (allWithInput (test := fun x i =>
    passes (b+1) (T.guard (s x).length) (Parsing.candidate T.letter (s x)) ((p x).take i))
    (range.comp (unary_succ.comp ((length_list _).comp hp))) ha)

theorem Test.matches (T : Test r b e) (hb : 1 ≤ b) {s : Encoding.Bits} {u : Input K}
    (hx : Input.decode r s = some u) (p : List ℕ) :
    order b (T.guard s.length) (Flat.data u.train) p = true ↔
    ∃ w : List (Fin u.d), w.map Fin.val = p ∧ Fits u.eval b w := by
  exact order_iff u p hb (T.correct hx)

theorem decoded (T : Test r b e) {s : Encoding.Bits} {u : Input K}
    (hx : Input.decode r s = some u) :
    Parsing.valid T.letter s = true ∧ Parsing.candidate T.letter s = Flat.data u.train := by
  have h := Parsing.parse_eq_decode T.letter r s
  have hv := (Parsing.valid_iff T.letter r s).mpr ⟨u,hx⟩
  rw [hx,Option.map_some,Parsing.parse,ite_eq_left hv] at h
  exact ⟨hv,Option.some.inj h⟩

def given (r : Reader c) (b : ℕ) : Set (Encoding.Bits × List ℕ) :=
  {p | ∃ u, Input.decode r p.1 = some u ∧
    ∃ w : List (Fin u.d), w.map Fin.val = p.2 ∧ Fits u.eval b w}

theorem Test.given_mem (T : Test r b e) (hb : 1 ≤ b) :
    given r b ∈ P (encProd encBits (encList encUnary)) := by
  have hs := fst encBits (encList encUnary)
  have hp := snd encBits (encList encUnary)
  refine ⟨_,bool_and' ((Parsing.valid_time T.fast).comp hs) (T.time hs hp),?_⟩
  intro p
  change _ ↔ (Parsing.valid T.letter p.1 && order b (T.guard p.1.length)
    (Parsing.candidate T.letter p.1) p.2) = true
  rw [Bool.and_eq_true]
  constructor
  · rintro ⟨u,hx,hw⟩
    obtain ⟨hv,he⟩ := decoded T hx
    rw [he]
    exact ⟨hv,(T.matches hb hx _).mpr hw⟩
  · rintro ⟨hv,hw⟩
    obtain ⟨u,hx⟩ := (Parsing.valid_iff _ r _).mp hv
    rw [(decoded T hx).2] at hw
    exact ⟨u,hx,(T.matches hb hx _).mp hw⟩

theorem Test.one_mem (T : Test r 1 e) : language r 1 ∈ P encBits := by
  have hp := range.comp ((length_list _).comp (Parsing.candidate_time T.fast))
  refine ⟨_,bool_and' (Parsing.valid_time T.fast) (T.time id' hp),?_⟩
  intro s
  change Accepts r 1 s ↔ (Parsing.valid T.letter s && order 1 (T.guard s.length)
    (Parsing.candidate T.letter s) (List.range (Parsing.candidate T.letter s).length)) = true
  rw [Bool.and_eq_true]
  constructor
  · rintro ⟨u,hx,ho⟩
    obtain ⟨hv,he⟩ := decoded T hx
    rw [he]
    exact ⟨hv,(supplied u (T.correct hx)).mpr ho⟩
  · rintro ⟨hv,ho⟩
    obtain ⟨u,hx⟩ := (Parsing.valid_iff _ r _).mp hv
    rw [(decoded T hx).2] at ho
    exact ⟨u,hx,(supplied u (T.correct hx)).mp ho⟩

theorem rational_given_mem_P (hb : 1 ≤ b) :
    given ratReader b ∈ P (encProd encBits (encList encUnary)) := (testQ b).given_mem hb

theorem finite_given_mem_P [Fintype K] (r : Reader c) (hb : 1 ≤ b) :
    given r b ∈ P (encProd encBits (encList encUnary)) := (testF r b).given_mem hb

theorem rational_one_mem_P : language ratReader 1 ∈ P encBits := (testQ 1).one_mem

theorem finite_one_mem_P [Fintype K] (r : Reader c) : language r 1 ∈ P encBits :=
  (testF r 1).one_mem

end TTOrder.RawBasis
