module

public import TTOrder.Cost.Queue.Slots

/-! The two possible small dimensions need different tests. In
dimension two the ordinary slot is read from the interval table.
In dimension three its reversal supplies the dual slot. -/

@[expose] public section
namespace TTOrder.Queue
open Finset Search Selection Product Module

def two {D : Type} (M : Store) (l : List D) (z : D → Word → Batch) (B : Word) :=
  (read M B).2.2 :: l.map fun c => z c B

def three (z : Word → Batch) (B : Word) := [z B,z B]

variable {I K D : Type} [DecidableEq I] [Fintype I] [Field K] {n : I → ℕ}
  {v : View I} {T : Tensor K n} {J L R S : Finset I} {m : Memo I} {M : Store}
  {f : Prepare.Values I} {F : Finset (Finset I)}
  {p : Pivot T (outer T L R S) Sᶜ (cutRank T S)}
  {A : Subalgebra K (Matrix (Fin (cutRank T S)) (Fin (cutRank T S)) K)}
  {hf : UniformFamily p.V (family T L R S) F A}

theorem rated_three {z : Word → Batch} (h₃ : finrank K A = 3)
    (h : ∀ B ∈ F, SlotOk v hf m B .regular (z (v.key B))) :
    Rated v hf m (three z) := by
  constructor
  · refine ⟨[.regular,.dual],fun τ => by simp [Prepare.labels,h₃],?_⟩
    intro B hb
    exact List.cons.injEq _ _ _ _ |>.mpr ⟨(h B hb).1,by
      exact congrArg (fun b => [b]) ((h B hb).dual h₃).1⟩
  · intro B hb τ hv
    cases τ with
    | regular => exact (h B hb).into List.mem_cons_self hv
    | dual => exact ((h B hb).dual h₃).into List.mem_cons_self hv
    | plus χ => have hu : finrank K A = 2 := hv.1; omega

theorem rated_two {l : List D} {z : D → Word → Batch}
    (h₂ : finrank K A = 2) (u : List (A →ₐ[K] K)) (c : (A →ₐ[K] K) → D)
    (hu : ∀ χ, χ ∈ u) (he : l = u.map c)
    (h₀ : ∀ B ∈ F, SlotOk v hf m B .regular (read M (v.key B)).2.2)
    (h : ∀ B ∈ F, ∀ χ, SlotOk v hf m B (.plus χ) (z (c χ) (v.key B))) :
    Rated v hf m (two M l z) := by
  subst l
  constructor
  · refine ⟨.regular :: u.map .plus,?_,?_⟩
    · intro τ
      simp [Prepare.labels,h₂,hu,Characters.mem_chars]
    · intro B hb
      simp only [marks,two,List.map_cons,List.map_map,(h₀ B hb).1]
      congr 1
      exact List.map_congr_left fun χ _ => (h B hb χ).1
  · intro B hb τ hv
    cases τ with
    | regular => exact (h₀ B hb).into List.mem_cons_self hv
    | dual => have hu : finrank K A = 3 := hv.1.1; omega
    | plus χ =>
      exact (h B hb χ).into (List.mem_cons_of_mem _
        (List.mem_map.mpr ⟨_,List.mem_map.mpr ⟨χ,hu χ,rfl⟩,rfl⟩)) hv

end TTOrder.Queue
