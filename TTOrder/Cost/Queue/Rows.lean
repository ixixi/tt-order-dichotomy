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

theorem pool_length (l : Row) (h : ∀ a ∈ l, a.length ≤ 1) :
    (pool l).length ≤ 1 + 2*l.length := by
  have h₁ : l.flatten.length ≤ l.length := by
    induction l with
    | nil => simp
    | cons a l ih =>
      rw [List.flatten_cons,List.length_append,List.length_cons]
      have := h _ List.mem_cons_self
      have := ih (fun _ hm => h _ (List.mem_cons_of_mem _ hm))
      omega
  simp only [pool,List.length_cons,List.length_append,List.length_map]
  omega

theorem rated_three {z : Word → Batch} (h₃ : finrank K A = 3)
    (h : ∀ B ∈ F, SlotOk v hf m B .regular (z (v.key B))) :
    Rated v hf m (three z) := by
  refine ⟨?_,?_,?_⟩
  · refine ⟨[.regular,.dual],fun τ => by simp [Prepare.labels,h₃],?_⟩
    intro B hb
    exact List.cons.injEq _ _ _ _ |>.mpr ⟨(h B hb).1,by
      exact congrArg (fun b => [b]) ((h B hb).dual h₃).1⟩
  · intro B hb τ hv
    cases τ with
    | regular => exact (h B hb).into List.mem_cons_self hv
    | dual => exact ((h B hb).dual h₃).into List.mem_cons_self hv
    | plus χ => have hu : finrank K A = 2 := hv.1; omega

  · intro B hb
    have he := pool_length (three z (v.key B)) (by
      intro a ha
      simp only [three,List.mem_cons,List.not_mem_nil,or_false,or_self] at ha
      exact ha.symm ▸ (h B hb).2.1)
    simpa [h₃,three] using he

theorem rated_two {l : List D} {z : D → Word → Batch}
    (h₂ : finrank K A = 2) (u : List (A →ₐ[K] K)) (c : (A →ₐ[K] K) → D)
    (hlen : u.length ≤ 2) (hu : ∀ χ, χ ∈ u) (he : l = u.map c)
    (h₀ : ∀ B ∈ F, SlotOk v hf m B .regular (read M (v.key B)).2.2)
    (h : ∀ B ∈ F, ∀ χ, SlotOk v hf m B (.plus χ) (z (c χ) (v.key B))) :
    Rated v hf m (two M l z) := by
  subst l
  refine ⟨?_,?_,?_⟩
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

  · intro B hb
    have he := pool_length (two M (u.map c) z (v.key B)) (by
      intro a ha
      rcases List.mem_cons.mp ha with rfl|ha
      · exact (h₀ B hb).2.1
      obtain ⟨d,hd,rfl⟩ := List.mem_map.mp ha
      obtain ⟨χ,_,rfl⟩ := List.mem_map.mp hd
      exact (h B hb χ).2.1)
    rw [ite_eq_left h₂]
    apply he.trans
    simp only [two,List.length_cons,List.length_map]
    omega

end TTOrder.Queue
