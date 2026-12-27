module

public import TTOrder.Algebra.Orbit

/-! The unordered character set used in the two-dimensional branch.
The ambient matrix algebra need not carry a commutative ring instance. -/

@[expose] public section
namespace TTOrder.Characters

open Module

variable {K : Type} [Field K] {j : ℕ}
  (A : Subalgebra K (Matrix (Fin j) (Fin j) K)) (ha : finrank K A = 2)

include ha in
theorem bound : Finite (A →ₐ[K] K) ∧ Nat.card (A →ₐ[K] K) ≤ 2 := by
  let : FiniteDimensional K A := finite_of_finrank_pos (by omega)
  have h := linearIndependent_algHom_toLinearMap K A K
  let : Finite (A →ₐ[K] K) := h.finite
  let : Fintype (A →ₐ[K] K) := Fintype.ofFinite _
  refine ⟨h.finite, ?_⟩
  rw [Nat.card_eq_fintype_card]
  exact h.fintype_card_le_finrank.trans_eq (Subspace.dual_finrank_eq.trans ha)

noncomputable def chars : List (A →ₐ[K] K) :=
  letI := (bound A ha).1
  letI := Fintype.ofFinite (A →ₐ[K] K)
  Finset.univ.toList

@[simp] theorem mem_chars (χ : A →ₐ[K] K) : χ ∈ chars A ha := by
  simp [chars]

theorem length_chars : (chars A ha).length ≤ 2 := by
  let : Finite (A →ₐ[K] K) := (bound A ha).1
  let : Fintype (A →ₐ[K] K) := Fintype.ofFinite _
  simpa [chars,Nat.card_eq_fintype_card] using (bound A ha).2

theorem nodup_chars : (chars A ha).Nodup := by
  exact Finset.nodup_toList _

end TTOrder.Characters
