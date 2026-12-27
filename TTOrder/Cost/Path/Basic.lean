module

public import TTOrder.Clock.Guard

/-! Local tests on the paths of §8. Positions start at zero on items.
The two guard words supply positions zero and clockSteps on the clock. -/

@[expose] public section
namespace TTOrder.Path

variable {I : Instance}

def before (I : Instance) (t : Track I) (k : ℕ) : Finset Color :=
  if k = 0 then ∅ else stepWord I t (k-1)

def after (I : Instance) (t : Track I) (k : ℕ) : Finset Color :=
  if k < steps I t then stepWord I t k else ∅

def value (x : Bits I) (t : Track I) (k : ℕ) : Bit :=
  if h : k ≤ steps I t then vertexBit x (vertexAt I t k h) else 0

def Test (c : Color) (L R : Finset Color) (a b : Bit) : Prop :=
  (c ∈ L → b = partnerBit c a) ∧
  (c ∉ L → c ∉ R → c = neutral ∨ b.val = c.val)

instance (c : Color) (L R : Finset Color) (a b : Bit) : Decidable (Test c L R a b) := by
  unfold Test
  infer_instance

def Local (x : Bits I) (c : Color) (t : Track I) (k : ℕ) : Prop :=
  Test c (before I t k) (after I t k) (value x t (k-1)) (value x t k)

def Along (x : Bits I) (c : Color) : Prop :=
  (∀ i : Item I, ∀ k < 4 * I.a i + 18, Local x c (some i) k) ∧
  (∀ j < clockSteps I - 1, Local x c none (j+1)) ∧
  (c = 0 → guardBit (endpointLabel x true) = value x none (clockSteps I - 1))

end TTOrder.Path
