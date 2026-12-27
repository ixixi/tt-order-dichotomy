module

public import TTOrder.Cost.FlatPivot
public import TTOrderMachine.Partial
import TTOrderMachine.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain

/-! The weights for a fixed grid and minor size form a constant
alphabet. The changing parts of a label are unary indices and the
number of processed axes. -/

@[expose] public section
namespace TTOrder.FlatPivot

open Cslib.Encoding Turing.MultiTapeTM ComputableInPolyTime RawBasis Partial
variable {K X : Type} {j m N : ℕ} {d : X ↪ List Bool} {e : K ↪ List Bool}

abbrev encRaw (e : K ↪ List Bool) := encList (encSymbol e)
abbrev encItem (e : K ↪ List Bool) := encProd (encList e) (encRaw e)
abbrev encPool (e : K ↪ List Bool) := encList (encItem e)

variable [Field K] {S : Finset K}

noncomputable def fixed (S : Finset K) (e : K ↪ List Bool) (j : ℕ) :=
  ((weights S j).map (fun l => (encList e l).length)).sum

noncomputable def limit (S : Finset K) (e : K ↪ List Bool) (j m N : ℕ) : ℕ :=
  let r := Height.maxRank j N
  framed r (2 * framed r m + 1 + framed N (2 * framed j N + 1 + fixed S e j))

noncomputable def keep (S : Finset K) (e : K ↪ List Bool) (j m N : ℕ) (A : Pool K) : Pool K :=
  if decide ((encPool e A).length ≤ limit S e j m N) then A else []

private theorem frame_bound {Y : Type} {f : Y ↪ List Bool} {r : ℕ} {l : List Y}
    (hl : l.length ≤ r) (hx : ∀ x ∈ l, (f x).length ≤ m) :
    (encList f l).length ≤ framed r m :=
  (Fixed.list_length_bound f l m hx).trans
    (Nat.add_le_add (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right _ hl)) hl)

theorem keep_guard (S : Finset K) {P : K → Prop} (h : ∀ x, P x → (e x).length ≤ m) :
    Guard P S j N (keep S e j m N) := by
  intro A ha hx
  have hb : (encPool e A).length ≤ limit S e j m N := by
    refine frame_bound ha ?_
    intro a ha'
    obtain ⟨hv,hy,hl,hz⟩ := hx a ha'
    rw [encItem,length_encProd]
    refine Nat.add_le_add (Nat.add_le_add_right
      (Nat.mul_le_mul_left 2 (frame_bound hv (fun x hh => h x (hy x hh)))) 1)
      (frame_bound hl ?_)
    intro z hh
    obtain ⟨v,hv,hm⟩ := hz z hh
    obtain ⟨x,y,rfl⟩ := (choice_iff _).mp hm
    rw [encSymbol,length_encProd]
    have hd := Local.key_digits x hv
    refine Nat.add_le_add (Nat.add_le_add_right (Nat.mul_le_mul_left 2 (frame_bound hd.1.le ?_)) 1) ?_
    · intro a ha
      rw [encUnary_apply,List.length_replicate]
      exact hd.2 a ha
    · have he : letters y ∈ weights S j := List.mem_map.mpr ⟨y,by simp,rfl⟩
      exact List.le_sum_of_mem (List.mem_map.mpr ⟨_,he,rfl⟩)
  simp only [keep,decide_eq_true hb,ite_true]

theorem keep_bound (S : Finset K) (e : K ↪ List Bool) (j m N : ℕ) (A : Pool K) :
    (encPool e (keep S e j m N A)).length ≤ limit S e j m N := by
  rw [keep]
  split
  · exact of_decide_eq_true ‹_›
  · simp [encPool]

private theorem frame_time {a b : X → ℕ} (ha : ComputableInPolyTime a d encUnary)
    (hb : ComputableInPolyTime b d encUnary) :
    ComputableInPolyTime (fun x => framed (a x) (b x)) d encUnary :=
  unary_add' (unary_mul' (const 2) (unary_mul' ha hb)) ha

variable {q : ℕ → ℕ}

theorem limit_time (S : Finset K) (e : K ↪ List Bool) (j : ℕ)
    (hq : ComputableInPolyTime q encUnary encUnary) :
    ComputableInPolyTime (fun N => limit S e j (q N) N) encUnary encUnary := by
  have hr := maxRank_time j
  have hv := unary_add' (unary_mul' (const 2) (frame_time hr hq)) (const 1)
  have ht : ComputableInPolyTime (fun N => 2*framed j N+1+fixed S e j) encUnary encUnary :=
    unary_add' (unary_add' (unary_mul' (const 2) (frame_time (const j) id')) (const 1)) (const _)
  exact frame_time hr (unary_add' hv (frame_time id' ht))

theorem keep_time (S : Finset K) (j : ℕ) (hq : ComputableInPolyTime q encUnary encUnary)
    {n : X → ℕ} {A : X → Pool K} (hn : ComputableInPolyTime n d encUnary)
    (ha : ComputableInPolyTime A d (encPool e)) :
    ComputableInPolyTime (fun x => keep S e j (q (n x)) (n x) (A x)) d (encPool e) := by
  have hw : ComputableInPolyTime (fun a => encPool e a) (encPool e) encBits := of_eq fun _ => rfl
  have hl := length_bits.comp (hw.comp ha)
  exact ite' (unary_le' hl ((limit_time S e j hq).comp hn)) ha (const [])

end TTOrder.FlatPivot
