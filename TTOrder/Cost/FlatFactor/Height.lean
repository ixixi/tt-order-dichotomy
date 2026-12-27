module

public import TTOrder.Cost.FlatFactor.Basic
public import TTOrder.Cost.Height.Input

/-! Common denominators for the leading block. Charging the full suffix
also covers a block whose fixed-axis product ends before the boundary. -/

@[expose] public section
namespace TTOrder.FlatFactor

open Encoding Height
variable {K : Type} [Field K] {m p q N : ℕ}

/-- Closure under starting a new leading block and extending the previous one. -/
structure Closed (P : List K → K → Prop) : Prop where
  unit : P [] 1
  fresh : ∀ {m p q} (G : Core K m p q) (l : List K) x i j,
    P (entries G ++ l) (G x i j)
  extend : ∀ {m p q} (G : Core K m p q) (l : List K) (x : Fin m)
    (i : Fin p) (f : Fin q → K), (∀ k, P l (f k)) →
      P (entries G ++ l) (∑ k, G x i k * f k)

def short (l : List ℚ) : ℚ → Prop := Cleared (denom l) (2 * payload l)

theorem short_closed : Closed short where
  unit := Cleared.one _
  fresh G l x i j := by
    have h := (core_cleared G x i j).mul (cleared_unit (denom_bound l))
    rw [mul_one] at h
    rw [short,denom_append,payload_append]
    exact h.mono (by omega)
  extend G l x i f hf := by
    have h := layer_count G i
    rw [Fintype.card_prod] at h
    have hk := (Nat.le_mul_of_pos_right _ (Fintype.card_pos_iff.mpr ⟨x⟩)).trans h
    rw [short,denom_append,payload_append]
    exact (Cleared.sum (fun k => (core_cleared G x i k).mul (hf k)) hk).mono (by omega)

theorem short_word {l : List ℚ} {y : ℚ} (h : short l y) (hl : payload l ≤ N) :
    (rationals.put y).length ≤ 6*N + 11 := by
  have hw := Cleared.word h (denom_pos l) (denom_bound l)
  omega

theorem closed_trivial (K : Type) [Field K] : Closed (fun _ (_ : K) => True) :=
  ⟨trivial,fun _ _ _ _ _ => trivial,fun _ _ _ _ _ _ => trivial⟩

def Guard (ok : Check K) (P : List K → K → Prop) (l : List K) (N : ℕ) : Prop :=
  ∀ {m p q} (G : Core K m p q), m ≤ N → p ≤ N → q ≤ N →
    (∀ x i j, P l (G x i j)) → ok (Flat.block G) = true

def Safe (ok : Check K) (P : List K → K → Prop) (l : List K) (N : ℕ) : Prop :=
  ∀ l' : List K, (∃ u, u ++ l' = l) → Guard ok P l' N

omit [Field K] in
theorem Safe.tail {l : List K} {ok : Check K} {P : List K → K → Prop} {u : List K}
    (h : Safe ok P (u ++ l) N) : Safe ok P l N := by
  rintro l' ⟨v,rfl⟩
  exact h _ ⟨u ++ v,List.append_assoc ..⟩

end TTOrder.FlatFactor
