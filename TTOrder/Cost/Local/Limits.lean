module

public import TTOrder.Cost.Local.Raw

/-! A small witness need not contain the entire domain of the verifier. -/

@[expose] public section
namespace TTOrder.Local
open Height
variable {K : Type} {j : ℕ}

def Digits (j N : ℕ) (l : List ℕ) : Prop :=
  l.length = j ∧ ∀ x ∈ l, x ≤ N

def Limits (P : K → Prop) (N : ℕ) (A : Raw K j) : Prop :=
  let r := maxRank j N
  A.1 ≤ r ∧ A.2.1.length ≤ r*r ∧ A.2.2.length ≤ N^j*r*r ∧
  (∀ a ∈ A.2.1, a.1.1 ≤ r ∧ Digits j N a.1.2.2 ∧ P a.2) ∧
  (∀ a ∈ A.2.2, Digits j N a.1.1 ∧ a.1.2.1 ≤ r ∧ a.1.2.2 ≤ r ∧ P a.2)

def ShortCert (P : K → Prop) (N : ℕ) (z : Cert K j) : Prop :=
  z.2.2.length ≤ N+1 ∧ ∀ t ∈ z.2.2, t.length ≤ N+1 ∧ ∀ A ∈ t, Limits P N A

end TTOrder.Local
