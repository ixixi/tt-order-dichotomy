module

public import TTOrderMachine.Components

/-! A search procedure for connected nonzero tensors. The running time
bound applies to all strings, including invalid inputs and no instances. -/

@[expose] public section
namespace TTOrder.Grouping

open Encoding Cslib.Encoding Turing.MultiTapeTM

variable {K L : Type} [Field K] [Field L] {c : Code K}

def ConnectedSearch (r : Reader c) (φ : K →+* L) (b : ℕ) : Prop :=
  ∃ g : Encoding.Bits → List ℕ, ComputableInPolyTime g encBits (encList encUnary) ∧
    ∀ {s : Encoding.Bits} {u : Input K}, Input.decode r s = some u →
      let T := fun x => φ (u.eval x)
      T ≠ 0 → (∀ i j, SameComponent T i j) → HasOrder T b →
        ∃ w, Fits T b w ∧ w.map Fin.val = g s

end TTOrder.Grouping
