module

public import TTOrder.Cost.RawBasis.Scan
public import TTOrderMachine.RowSelect
public import TTOrderMachine.LocalTime.Values
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import TTOrderMachine.Length

/-! A size check on the retained rows. Both list levels use framed
encodings. The cost of the check includes encoding every entry, even
if the complete table is then discarded. -/

@[expose] public section
namespace TTOrder.RawBasis

open Cslib.Encoding Turing.MultiTapeTM ComputableInPolyTime Local

variable {K X : Type} {j m N : ℕ}
  {d : X ↪ List Bool} {e : K ↪ List Bool}

abbrev encRows (e : K ↪ List Bool) := encList (encList e)

def framed (r m : ℕ) : ℕ := 2*(r*m)+r

def budget (j m N : ℕ) : ℕ :=
  let r := Height.maxRank j N
  framed r (framed r m)

def clip (e : K ↪ List Bool) (j m N : ℕ) (A : Rows K) : Rows K :=
  if decide ((encRows e A).length ≤ budget j m N) then A else []

private theorem bound {l : List K} {r : ℕ} (hl : l.length ≤ r)
    (ha : ∀ x ∈ l, (e x).length ≤ m) : (encList e l).length ≤ framed r m :=
  (Fixed.list_length_bound e l m ha).trans
    (Nat.add_le_add (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right m hl)) hl)

theorem clip_eq {A : Rows K} (hA : A.length ≤ Height.maxRank j N)
    (hv : ∀ v ∈ A, v.length ≤ Height.maxRank j N)
    (hx : ∀ v ∈ A, ∀ a ∈ v, (e a).length ≤ m) : clip e j m N A = A := by
  have h : (encRows e A).length ≤ budget j m N :=
    bound hA (fun v hh => bound (hv v hh) (hx v hh))
  simp only [clip,decide_eq_true h,ite_true]

theorem finite_clip [Finite K] {A : Rows K} (hA : A.length ≤ Height.maxRank j N)
    (hv : ∀ v ∈ A, v.length ≤ Height.maxRank j N) :
    clip (encFinite K) j (Nat.card K) N A = A :=
  clip_eq hA hv (fun _ _ a _ => (length_encFinite_lt a).le)

theorem rational_clip {A : Rows ℚ} (hA : A.length ≤ Height.maxRank j N)
    (hv : ∀ v ∈ A, v.length ≤ Height.maxRank j N)
    (hx : ∀ v ∈ A, ∀ a ∈ v, Small j N a) :
    clip encRat j (bits j N) N A = A :=
  clip_eq hA hv (fun v hh a ha => (Flat.encRat_le_word a).trans (hx v hh a ha))

theorem clip_bound (e : K ↪ List Bool) (j m N : ℕ) (A : Rows K) :
    (encRows e (clip e j m N A)).length ≤ budget j m N := by
  rw [clip]
  split
  · exact of_decide_eq_true ‹_›
  · simp [encRows]

private theorem framed_time {r q : X → ℕ}
    (hr : ComputableInPolyTime r d encUnary) (hq : ComputableInPolyTime q d encUnary) :
    ComputableInPolyTime (fun x => framed (r x) (q x)) d encUnary :=
  unary_add' (unary_mul' (const 2) (unary_mul' hr hq)) hr

theorem maxRank_time (j : ℕ) :
    ComputableInPolyTime (Height.maxRank j) encUnary encUnary :=
  unary_mul' (const j.factorial) (unary_pow j)

theorem bits_time (j : ℕ) : ComputableInPolyTime (bits j) encUnary encUnary := by
  have hr := maxRank_time j
  have ht : ComputableInPolyTime (fun n => n*j) encUnary encUnary :=
    unary_mul' id' (const j)
  have hl := unary_add' (unary_mul' (const 6) ht) (const 11)
  have ha := unary_add' (unary_mul' hr hr) (unary_mul' (unary_mul' (const 2) ht) hr)
  exact unary_max.comp (hl.prod (unary_add' (unary_mul' (const 4) ha) (const 11)))

theorem budget_time (j : ℕ) {q : ℕ → ℕ} (hq : ComputableInPolyTime q encUnary encUnary) :
    ComputableInPolyTime (fun n => budget j (q n) n) encUnary encUnary :=
  framed_time (maxRank_time j) (framed_time (maxRank_time j) hq)

theorem clip_time (j : ℕ) {q : ℕ → ℕ} (hq : ComputableInPolyTime q encUnary encUnary)
    {n : X → ℕ} {A : X → Rows K} (hn : ComputableInPolyTime n d encUnary)
    (ha : ComputableInPolyTime A d (encRows e)) :
    ComputableInPolyTime (fun x => clip e j (q (n x)) (n x) (A x)) d (encRows e) := by
  have hw : ComputableInPolyTime (fun B => encRows e B) (encRows e) encBits := of_eq fun _ => rfl
  have hl := length_bits.comp (hw.comp ha)
  exact ite' (unary_le' hl ((budget_time j hq).comp hn)) ha (const [])

end TTOrder.RawBasis
