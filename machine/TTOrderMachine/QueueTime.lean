module

public import TTOrder.Cost.Queue.Search
public import TTOrderMachine.ScanTime
import TTOrderMachine.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.EraseDupsBy

/-! Compilation of the two passes over the table. The polynomial
bound on intermediate lists is enforced even for invalid inputs. -/

@[expose] public section
namespace TTOrder.Queue
open Cslib.Encoding Turing.MultiTapeTM ComputableInPolyTime

abbrev encWord := encList encUnary
abbrev encBatch := encList encWord

variable {X A : Type} {e : X ↪ List Bool} {c : A ↪ List Bool}

def bound (N : ℕ) := RawBasis.framed (tableBound N 182) (RawBasis.framed N N)

def trim (N : ℕ) (l : Batch) := if decide ((encBatch l).length ≤ bound N) then l else []

theorem trim_eq {N : ℕ} (l : Batch) (hl : FitsSpace N l) : trim N l = l := by
  have aux (w : Word) (hw : w ∈ l) : (encWord w).length ≤ RawBasis.framed N N := by
    have hh (i : ℕ) (hi : i ∈ w) : (encUnary i).length ≤ N := by
      rw [encUnary_apply,List.length_replicate]
      exact ((hl.2 w hw).2 i hi).le
    have hm := (hl.2 w hw).1
    exact (Fixed.list_length_bound _ _ _ hh).trans
      (Nat.add_le_add (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right _ hm)) hm)
  have hb : (encBatch l).length ≤ bound N :=
    (Fixed.list_length_bound _ _ _ aux).trans
      (Nat.add_le_add (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right _ hl.1)) hl.1)
  exact ite_eq_left (decide_eq_true hb)

theorem trim_size (N : ℕ) (l : Batch) : (encBatch (trim N l)).length ≤ bound N := by
  rw [trim]
  split
  · exact of_decide_eq_true (by assumption)
  · exact Nat.zero_le _

theorem frame_time {f g : X → ℕ}
    (hf : ComputableInPolyTime f e encUnary) (hg : ComputableInPolyTime g e encUnary) :
    ComputableInPolyTime (fun x => RawBasis.framed (f x) (g x)) e encUnary :=
  unary_add' (unary_mul' (const 2) (unary_mul' hf hg)) hf

theorem bound_time : ComputableInPolyTime bound encUnary encUnary := by
  have hh : ComputableInPolyTime (fun n => tableBound n 182) encUnary encUnary :=
    unary_add' (const 1) (unary_mul' id' (unary_add' (const 1)
      (unary_mul' ((unary_pow 182).comp unary_succ) id')))
  exact frame_time hh (frame_time id' id')

theorem trim_time {N : X → ℕ} {l : X → Batch} (hn : ComputableInPolyTime N e encUnary)
    (hl : ComputableInPolyTime l e encBatch) :
    ComputableInPolyTime (fun x => trim (N x) (l x)) e encBatch := by
  have he : ComputableInPolyTime (fun a => encBatch a) encBatch encBits := of_eq fun _ => rfl
  exact ite' (unary_le' (length_bits.comp (he.comp hl)) (bound_time.comp hn)) hl (const [])

/-- Iterate a parameter-dependent step a unary number of times. -/
theorem iterate_time {t m : X → ℕ} {u : X → A} {step : X → A → A}
    (ht : ComputableInPolyTime t e encUnary) (hm : ComputableInPolyTime m e encUnary)
    (hu : ComputableInPolyTime u e c)
    (hf : ComputableInPolyTime (fun p : X × A => step p.1 p.2) (encProd e c) c)
    (hb : ∀ x a, (c (step x a)).length ≤ m x) {v : X → ℕ → A}
    (hz : ∀ x, v x 0 = u x) (hs : ∀ x j, v x (j+1) = step x (v x j)) :
    ComputableInPolyTime (fun x => v x (t x)) e c := by
  have h := foldlWith_of_bounded_growth (encA := encUnary)
    (step := fun x a _ => step x a) id' (range.comp ht) hu (hf.comp (fst _ _)) hm.polyBounded
    (fun x a _ _ => (hb x a).trans (Nat.le_add_left ..))
  have he (x : X) (n : ℕ) :
      (List.range n).foldl (fun a _ => step x a) (u x) = v x n := by
    induction n with
    | zero => exact (hz x).symm
    | succ n ih => rw [List.range_succ,List.foldl_append,ih,hs]; rfl
  exact h.of_enc_eq (fun x => congrArg c (he x (t x)).symm)

structure Fast (e : X ↪ List Bool) (q : X → Job) (N : X → ℕ) : Prop where
  size : ComputableInPolyTime N e encUnary
  guard : ∀ x, (q x).guard = trim (N x)
  goal : ComputableInPolyTime (fun x => (q x).goal) e encWord
  next : ComputableInPolyTime (fun p : X × Word => (q p.1).next p.2) (encProd e encWord) encBatch
  lift : ComputableInPolyTime (fun p : (X × Word) × Word => (q p.1.1).lift p.1.2 p.2)
    (encProd (encProd e encWord) encWord) encBatch
  test : ComputableInPolyTime (fun p : (X × Word) × Word => (q p.1.1).test p.1.2 p.2)
    (encProd (encProd e encWord) encWord) encBool

namespace Fast
variable {q : X → Job} {N : X → ℕ} (h : Fast e q N)
include h

theorem keys : ComputableInPolyTime (fun x => (q x).keys (q x).goal.length) e encBatch := by
  have ha := fst e encBatch
  have hb := snd e encBatch
  have hl := flatMapWithInput (f := fun x : X × Batch => (q x.1).next) hb
    (h.next.comp ((ha.comp (fst _ encWord)).prod (snd _ _)))
  have hg := dedup ((cons encWord).comp ((h.goal.comp ha).prod hl))
  have hstep := trim_time (h.size.comp ha) hg
  exact iterate_time (step := fun x l => trim (N x) ((q x).grow l))
    (v := fun x => (q x).keys) ((length_list _).comp h.goal) (bound_time.comp h.size)
    ((cons encWord).comp (h.goal.prod (const []))) hstep (fun _ _ => trim_size _ _)
    (fun _ => rfl) (by intro x t; rw [Job.keys,h.guard])

theorem pick {p : A → X} {s : A → Word} {l : A → Batch}
    (hp : ComputableInPolyTime p c e) (hs : ComputableInPolyTime s c encWord)
    (hl : ComputableInPolyTime l c encBatch) :
    ComputableInPolyTime (fun x => (q (p x)).pick (s x) (l x)) c encBatch := by
  have hf := filterWithInput (test := fun x : A => (q (p x)).test (s x)) hl
    (h.test.comp (((hp.prod hs).comp (fst _ encWord)).prod (snd _ _)))
  exact listTakeWithInput hf (const 1)

theorem round : ComputableInPolyTime
    (fun x : X × Batch => (q x.1).round ((q x.1).keys (q x.1).goal.length) x.2)
      (encProd e encBatch) encBatch := by
  let d := encProd e encBatch
  have hp := fst d encWord
  have hs := snd d encWord
  have hl := flatMapWithInput (f := fun x : (X × Batch) × Word => (q x.1.1).lift x.2)
    (snd' hp) (h.lift.comp ((((fst' hp).prod hs).comp (fst _ encWord)).prod (snd _ _)))
  have ha := h.pick (fst' hp) hs ((cons encWord).comp ((const []).prod hl))
  exact flatMapWithInput (f := fun x : X × Batch => (q x.1).attempt x.2)
    (h.keys.comp (fst _ _)) ha

theorem bank : ComputableInPolyTime (fun x =>
    (q x).bank ((q x).keys (q x).goal.length) ((q x).goal.length+1)) e encBatch := by
  have hstep := trim_time (h.size.comp (fst _ encBatch)) h.round
  exact iterate_time (step := fun x l =>
    trim (N x) ((q x).round ((q x).keys (q x).goal.length) l))
    (v := fun x => (q x).bank ((q x).keys (q x).goal.length))
    (unary_succ.comp ((length_list _).comp h.goal)) (bound_time.comp h.size)
    (const []) hstep (fun _ _ => trim_size _ _) (fun _ => rfl)
    (by intro x t; rw [Job.bank,h.guard])

theorem out : ComputableInPolyTime (fun x => (q x).out) e encBatch :=
  h.pick id' h.goal h.bank

end Fast
end TTOrder.Queue
