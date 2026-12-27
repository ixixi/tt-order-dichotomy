module

public import TTOrder.Cost.FlatFactor
public import TTOrderMachine.BuildTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List.Size

/-! Guard only the new leading block. Its framed length bounds the
increase per step for arbitrary input strings and accumulators. -/

@[expose] public section
namespace TTOrder.FlatFactor

open Encoding Cslib.Encoding Turing.MultiTapeTM

variable {K : Type} {e : K ↪ Bits} {N b : ℕ}

abbrev encLayer (e : K ↪ Bits) := encProd (Flat.encBlock e) (encProd encUnary encBool)
abbrev encState (e : K ↪ Bits) := encProd encBool (Flat.encData e)

def limit (b N : ℕ) := 6*N + 3 + (N*N*N)*(2*b+1)

def growth (b N : ℕ) := 2 * limit b N + 1

def fits (e : K ↪ Bits) (b N : ℕ) (g : Flat.Block K) :=
  decide ((Flat.encBlock e g).length ≤ limit b N)

theorem guard {P : List K → K → Prop} {l : List K}
    (h : ∀ y, P l y → (e y).length ≤ b) : Guard (fits e b N) P l N := by
  intro m p q G hm hp hq hs
  have he : (encList e (entries G)).length ≤ (N*N*N)*(2*b+1) := by
    apply (length_encList_le e _ (b := b) ?_).trans
    · rw [entries_length]
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.mul_le_mul hm hp) hq)
    intro y hy
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hy
    exact h _ (hs _ _ _)
  simp only [fits,Flat.block,Flat.encBlock,length_encProd,encUnary_apply,List.length_replicate,
    decide_eq_true_eq,limit]
  omega

theorem rational_safe {s : Bits} {X : Input ℚ} (hx : Input.decode ratReader s = some X) :
    Safe (fits encRat (6*s.length+11) s.length) short (coefficients X.train) s.length := by
  rintro l ⟨u,hu⟩
  have h := Height.input_bounds hx
  rw [← hu,Height.payload_append] at h
  apply guard
  exact fun y hy => (Flat.encRat_le_word y).trans (short_word hy (by omega))

theorem finite_safe [Finite K] (N : ℕ) (l : List K) :
    Safe (fits (encFinite K) (Nat.card K) N) (fun _ _ => True) l N := by
  intro u _
  apply guard
  exact fun y _ => (length_encFinite_lt y).le

theorem push_bound (g : Flat.Block K) (u : Flat.Data K) :
    (Flat.encData e (push (fits e b N) g u)).length ≤ (Flat.encData e u).length + growth b N := by
  rw [push]
  split
  · next h =>
    have he := of_decide_eq_true h
    simp only [Flat.encData,encList_cons,List.length_append,length_delimit,growth]
    omega
  · exact Nat.le_add_right ..

theorem step_bound [Field K] (s : State K) (t : Layer K) :
    (encState e (step (fits e b N) t s)).length ≤ (encState e s).length + growth b N := by
  simp only [encState,step,length_encProd,Cslib.Encoding.encBool_apply,List.length_singleton,Nat.add_assoc]
  apply Nat.add_le_add_left
  apply Nat.add_le_add_left
  split
  · exact push_bound _ _
  · exact (push_bound _ _).trans (Nat.add_le_add_right
      (length_encList_sublist (Flat.encBlock e) (List.tail_sublist _)) _)

end TTOrder.FlatFactor
