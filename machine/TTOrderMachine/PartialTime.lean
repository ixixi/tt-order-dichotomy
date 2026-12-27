module

public import TTOrderMachine.PartialTime.Sweep
public import TTOrder.Cost.Six
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain

/-! Partial rank tests over a fixed grid, and the entrywise field
extension used for small fields. All bounds hold on arbitrary tables. -/

@[expose] public section
namespace TTOrder

open Cslib.Encoding Turing.MultiTapeTM ComputableInPolyTime

namespace Partial

open Local RawBasis

variable {K : Type} [Field K] [DecidableEq K] {e : K ↪ List Bool}

abbrev encInput (e : K ↪ List Bool) :=
  encProd encUnary (encProd (Flat.encData e) (encProd (encList encUnary) (encList encUnary)))

theorem check_time (S : Finset K) (j : ℕ) (op : Operations e) (hr : RankTime e)
    {q : ℕ → ℕ} (hq : ComputableInPolyTime q encUnary encUnary) :
    ComputableInPolyTime (fun p : ℕ × Flat.Data K × List ℕ × List ℕ =>
        check S j (clip e j (q p.1) p.1) p.2.1 p.2.2.1 p.2.2.2)
      (encInput e) encBool := by
  let henc := encProd (Flat.encData e) (encProd (encList encUnary) (encList encUnary))
  have hn := fst encUnary henc
  have hp := snd encUnary henc
  have hl := layers_time (fst' hp) (fst' (snd' hp)) (snd' (snd' hp))
  have ha := sweep_time S j op hr hq hn hl
  have hv := snd (encInput e) (encList e)
  exact allWithInput (test := fun _ v => decide (signSum j v = 0)) ha
    (decide_eq' (signSum_time j op hv) (const 0))

theorem finite_time (K : Type) [Field K] [Fintype K] [DecidableEq K] (S : Finset K) (j : ℕ) :
    ComputableInPolyTime (fun p : ℕ × Flat.Data K × List ℕ × List ℕ =>
        check S j (clip (encFinite K) j (Nat.card K) p.1) p.2.1 p.2.2.1 p.2.2.2)
      (encInput (encFinite K)) encBool :=
  check_time S j (finite_operations K) (finite_rank_time K) (q := fun _ => Nat.card K) (const _)

theorem allowance_time (j : ℕ) : ComputableInPolyTime
    (fun n => 2*Height.rowBits j n n + 2*(n*j) + 11) encUnary encUnary := by
  have hrow : ComputableInPolyTime (fun n => Height.rowBits j n n) encUnary encUnary :=
    unary_mul' (unary_add' (unary_mul' (const 2) id') (unary_mul' (const (j+j)) id')) (const j)
  exact unary_add' (unary_add' (unary_mul' (const 2) hrow)
    (unary_mul' (const 2) (unary_mul' id' (const j)))) (const 11)

theorem rational_time (j : ℕ) :
    ComputableInPolyTime (fun p : ℕ × Flat.Data ℚ × List ℕ × List ℕ =>
        check (Height.grid j) j (clip encRat j (2*Height.rowBits j p.1 p.1 + 2*(p.1*j) + 11) p.1)
          p.2.1 p.2.2.1 p.2.2.2)
      (encInput encRat) encBool :=
  check_time (Height.grid j) j rational_operations rational_rank_time
    (q := fun n => 2*Height.rowBits j n n + 2*(n*j) + 11) (allowance_time j)

end Partial

namespace Six

variable {K L : Type} [Field K] [Field L] [Finite K] [Finite L]

theorem mapBlock_time (φ : K →+* L) :
    ComputableInPolyTime (mapBlock φ) (Flat.encBlock (encFinite K)) (Flat.encBlock (encFinite L)) := by
  have h : ComputableInPolyTime (fun g => g)
      (Flat.encBlock (encFinite K)) (Flat.encBlock (encFinite K)) := id'
  have hφ : ComputableInPolyTime (fun x => φ x) (encFinite K) (encFinite L) := of_finite _
  have he := mapWithInput (f := fun _ x => φ x) (snd' (snd' (snd' h))) (hφ.comp (snd' id'))
  exact (fst' h).prod ((fst' (snd' h)).prod ((fst' (snd' (snd' h))).prod he))

theorem map_time (φ : K →+* L) :
    ComputableInPolyTime (fun u : Flat.Data K => u.map (mapBlock φ))
      (Flat.encData (encFinite K)) (Flat.encData (encFinite L)) :=
  mapWithInput (f := fun _ => mapBlock φ) id' ((mapBlock_time φ).comp (snd' id'))

end Six
end TTOrder
