module

public import TTOrderMachine.LocalTime.Values
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership

/-! At fixed minor size, the verifier has four loops over local data.
It checks the row bound and all the stipulated transition equalities. -/

@[expose] public section
namespace TTOrder.Local

open Cslib.Encoding Turing.MultiTapeTM ComputableInPolyTime

variable {K X : Type} [Field K] {j : ℕ}
  {d : X ↪ List Bool} {e : K ↪ List Bool}

variable [DecidableEq K] {A B : X → Raw K j} {g : X → Flat.Block K} {l : X → Bool}

theorem initial_time (op : Operations e) (hA : ComputableInPolyTime A d (encRaw e j)) :
    ComputableInPolyTime (fun p => initial (A p)) d encBool :=
  allWithInput (test := fun p a => decide (signed (A p) a = 0)) (range.comp (fst' hA))
    (decide_eq' (signed_time op (hA.comp (fst d encUnary)) (snd d encUnary)) (const 0))

theorem terminal_time (hA : ComputableInPolyTime A d (encRaw e j)) :
    ComputableInPolyTime (fun p => terminal (A p)) d encBool := by
  have hp := fst d (encFinite (Perm j))
  have hs := snd d (encFinite (Perm j))
  have hr := row_time (hA.comp hp) (const 0) hs (const (List.replicate j 0))
  exact bool_and' (decide_eq' (fst' hA) (const 1))
    (allWithInput (encA := encFinite (Perm j))
      (test := fun p s => decide (row (A p) 0 s (List.replicate j 0) = 1))
      (const (perms j)) (decide_eq' hr (const 1)))

private theorem columns_time (op : Operations e) {z : X → List ℕ} {a : X → ℕ} {s : X → Perm j}
    (hA : ComputableInPolyTime A d (encRaw e j)) (hB : ComputableInPolyTime B d (encRaw e j))
    (hg : ComputableInPolyTime g d (Flat.encBlock e)) (hl : ComputableInPolyTime l d encBool)
    (hz : ComputableInPolyTime z d (encList encUnary)) (ha : ComputableInPolyTime a d encUnary)
    (hs : ComputableInPolyTime s d (encFinite (Perm j))) :
    ComputableInPolyTime (fun p => (tuples j (g p).2.1).all fun x =>
      decide (lhs (A p) (z p) (a p) (s p) x = rhs (B p) (g p) (l p) (z p) (a p) (s p) x))
      d encBool := by
  have hp := fst d (encList encUnary)
  have hx := snd d (encList encUnary)
  have hu := lhs_time op (hA.comp hp) (hz.comp hp) (ha.comp hp) (hs.comp hp) hx
  have hv := rhs_time op (hB.comp hp) (hg.comp hp) (hl.comp hp)
    (hz.comp hp) (ha.comp hp) (hs.comp hp) hx
  exact allWithInput (test := fun p x => decide
    (lhs (A p) (z p) (a p) (s p) x = rhs (B p) (g p) (l p) (z p) (a p) (s p) x))
    ((tuples_time j).comp (fst' (snd' hg))) (decide_eq' hu hv)

private theorem permutations_time (op : Operations e) {z : X → List ℕ} {a : X → ℕ}
    (hA : ComputableInPolyTime A d (encRaw e j)) (hB : ComputableInPolyTime B d (encRaw e j))
    (hg : ComputableInPolyTime g d (Flat.encBlock e)) (hl : ComputableInPolyTime l d encBool)
    (hz : ComputableInPolyTime z d (encList encUnary)) (ha : ComputableInPolyTime a d encUnary) :
    ComputableInPolyTime (fun p => (perms j).all fun s => (tuples j (g p).2.1).all fun x =>
      decide (lhs (A p) (z p) (a p) s x = rhs (B p) (g p) (l p) (z p) (a p) s x))
      d encBool := by
  have hp := fst d (encFinite (Perm j))
  exact allWithInput (encA := encFinite (Perm j))
    (test := fun p s => (tuples j (g p).2.1).all fun x =>
      decide (lhs (A p) (z p) (a p) s x = rhs (B p) (g p) (l p) (z p) (a p) s x))
    (const (perms j)) (columns_time op (hA.comp hp) (hB.comp hp) (hg.comp hp) (hl.comp hp)
      (hz.comp hp) (ha.comp hp) (snd d (encFinite (Perm j))))

private theorem rows_time (op : Operations e) {z : X → List ℕ}
    (hA : ComputableInPolyTime A d (encRaw e j)) (hB : ComputableInPolyTime B d (encRaw e j))
    (hg : ComputableInPolyTime g d (Flat.encBlock e)) (hl : ComputableInPolyTime l d encBool)
    (hz : ComputableInPolyTime z d (encList encUnary)) :
    ComputableInPolyTime (fun p => (List.range (B p).1).all fun a =>
      (perms j).all fun s => (tuples j (g p).2.1).all fun x =>
        decide (lhs (A p) (z p) a s x = rhs (B p) (g p) (l p) (z p) a s x))
      d encBool := by
  have hp := fst d encUnary
  exact allWithInput (test := fun p a => (perms j).all fun s =>
      (tuples j (g p).2.1).all fun x =>
        decide (lhs (A p) (z p) a s x = rhs (B p) (g p) (l p) (z p) a s x))
    (range.comp (fst' hB)) (permutations_time op (hA.comp hp) (hB.comp hp) (hg.comp hp)
      (hl.comp hp) (hz.comp hp) (snd d encUnary))

theorem transition_time (op : Operations e)
    (hA : ComputableInPolyTime A d (encRaw e j)) (hB : ComputableInPolyTime B d (encRaw e j))
    (hg : ComputableInPolyTime g d (Flat.encBlock e)) (hl : ComputableInPolyTime l d encBool) :
    ComputableInPolyTime (fun p => transition (A p) (B p) (g p) (l p)) d encBool := by
  have hp := fst d (encList encUnary)
  have hbound := unary_le' (fst' hA)
    (unary_mul' (const j.factorial) ((unary_pow j).comp (fst' (snd' hg))))
  exact bool_and' hbound
    (allWithInput (test := fun p z => (List.range (B p).1).all fun a =>
       (perms j).all fun s => (tuples j (g p).2.1).all fun x =>
        decide (lhs (A p) z a s x = rhs (B p) (g p) (l p) z a s x))
      ((tuples_time j).comp (fst' hg))
      (rows_time op (hA.comp hp) (hB.comp hp) (hg.comp hp) (hl.comp hp)
        (snd d (encList encUnary))))

end TTOrder.Local
