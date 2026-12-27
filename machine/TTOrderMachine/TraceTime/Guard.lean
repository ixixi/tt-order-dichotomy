module

public import TTOrder.Cost.Trace.Basic
public import TTOrderMachine.ScanTime
import TTOrderMachine.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain

/-! Every retained row carries a list of tuples of unary physical
indices. The row, label, pair and outer list all contribute to the
size bound. -/

@[expose] public section
namespace TTOrder.Labelled

open Cslib.Encoding Turing.MultiTapeTM ComputableInPolyTime Local RawBasis

variable {K X : Type} {j m N : ℕ} {d : X ↪ List Bool} {e : K ↪ List Bool}

abbrev encLabel := encList (encList encUnary)
abbrev encItem (e : K ↪ List Bool) := encProd (encList e) encLabel
abbrev encPool (e : K ↪ List Bool) := encList (encItem e)

def allowance (j m N : ℕ) : ℕ :=
  let r := Height.maxRank j N
  framed r (2 * framed r m + 1 + framed N (framed j N))

def keep (e : K ↪ List Bool) (j m N : ℕ) (A : Pool K) : Pool K :=
  if decide ((encPool e A).length ≤ allowance j m N) then A else []

private theorem frame_bound {r : ℕ} {l : List K} (hl : l.length ≤ r)
    (hx : ∀ x ∈ l, (e x).length ≤ m) : (encList e l).length ≤ framed r m :=
  (Fixed.list_length_bound e l m hx).trans
    (Nat.add_le_add (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right _ hl)) hl)

theorem keep_guard {P : K → Prop} (h : ∀ x, P x → (e x).length ≤ m) :
    Guard P j N (keep e j m N) := by
  intro A hA ha
  have hb : (encPool e A).length ≤ allowance j m N := by
    refine frame_bound hA ?_
    intro a ha'
    obtain ⟨hv,hx,hl,hz⟩ := ha a ha'
    rw [encItem,length_encProd]
    refine Nat.add_le_add (Nat.add_le_add_right
      (Nat.mul_le_mul_left 2 (frame_bound hv (fun x hh => h x (hx x hh)))) 1)
      (frame_bound hl ?_)
    intro z hh
    obtain ⟨hd,ht⟩ := hz z hh
    apply frame_bound hd.le
    intro i hi
    rw [encUnary_apply,List.length_replicate]
    exact ht i hi
  simp only [keep,decide_eq_true hb,ite_true]

theorem finite_guard (K : Type) [Finite K] (j N : ℕ) :
    Guard (fun _ => True) j N (keep (encFinite K) j (Nat.card K) N) :=
  keep_guard (fun x _ => (length_encFinite_lt x).le)

theorem rational_guard (j N : ℕ) :
    Guard (Small j N) j N (keep encRat j (bits j N) N) :=
  keep_guard (fun x hx => (Flat.encRat_le_word x).trans hx)

theorem keep_bound (e : K ↪ List Bool) (j m N : ℕ) (A : Pool K) :
    (encPool e (keep e j m N A)).length ≤ allowance j m N := by
  rw [keep]
  split
  · exact of_decide_eq_true ‹_›
  · simp [encPool]

private theorem frame_time {a b : X → ℕ} (ha : ComputableInPolyTime a d encUnary)
    (hb : ComputableInPolyTime b d encUnary) :
    ComputableInPolyTime (fun x => framed (a x) (b x)) d encUnary :=
  unary_add' (unary_mul' (const 2) (unary_mul' ha hb)) ha

variable {q : ℕ → ℕ}

theorem allowance_time (j : ℕ) (hq : ComputableInPolyTime q encUnary encUnary) :
    ComputableInPolyTime (fun N => allowance j (q N) N) encUnary encUnary := by
  have hr := maxRank_time j
  have hv := unary_add' (unary_mul' (const 2) (frame_time hr hq)) (const 1)
  exact frame_time hr (unary_add' hv (frame_time id' (frame_time (const j) id')))

theorem keep_time (j : ℕ) (hq : ComputableInPolyTime q encUnary encUnary)
    {n : X → ℕ} {A : X → Pool K} (hn : ComputableInPolyTime n d encUnary)
    (ha : ComputableInPolyTime A d (encPool e)) :
    ComputableInPolyTime (fun x => keep e j (q (n x)) (n x) (A x)) d (encPool e) := by
  have hw : ComputableInPolyTime (fun a => encPool e a) (encPool e) encBits := of_eq fun _ => rfl
  have hl := length_bits.comp (hw.comp ha)
  exact ite' (unary_le' hl ((allowance_time j hq).comp hn)) ha (const [])

end TTOrder.Labelled
