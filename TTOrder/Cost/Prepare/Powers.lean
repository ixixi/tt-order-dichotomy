module

public import TTOrder.Cost.Prepare.Shrink

/-! Saturate a list of generators under left multiplication. Once a
round fails to increase dimension, the current span contains the
generated algebra. Each round keeps at most j² original products. -/

@[expose] public section
namespace TTOrder.Prepare
open Module Submodule

variable {K : Type} [Field K] [DecidableEq K] {j : ℕ} (x : List (Mat K j))

def products (x y : List (Mat K j)) := y ++ (x ×ˢ y).map fun p => p.1*p.2

def powers : ℕ → List (Mat K j)
  | 0 => [1]
  | t+1 => prune (products x (powers t))

theorem powers_size (t : ℕ) : (powers x t).length ≤ j*j+1 := by
  cases t with
  | zero => simp [powers]
  | succ t => exact (prune_spec _).1.trans (Nat.le_succ _)

theorem powers_step (t : ℕ) :
    space (powers x t) ≤ space (powers x (t+1)) := by
  rw [powers,(prune_spec _).2,space,space]
  exact span_mono (fun _ h => List.mem_append_left _ h)

theorem powers_one (t : ℕ) : 1 ∈ space (powers x t) := by
  induction t with
  | zero => exact subset_span (show 1 ∈ powers x 0 from List.mem_cons_self)
  | succ t ih => exact powers_step x t ih

theorem powers_le (t : ℕ) {A : Subalgebra K (Mat K j)} (h : ∀ a ∈ x, a ∈ A) :
    space (powers x t) ≤ A.toSubmodule := by
  induction t with
  | zero =>
    rw [powers,space,span_le]
    rintro a (ha : a ∈ [1])
    obtain rfl := List.mem_singleton.mp ha
    exact A.one_mem
  | succ t ih =>
    rw [powers,(prune_spec _).2,space,span_le]
    intro a ha
    rcases List.mem_append.mp ha with hh|hh
    · exact ih (subset_span hh)
    obtain ⟨⟨a,b⟩,hab,rfl⟩ := List.mem_map.mp hh
    obtain ⟨ha,hb⟩ := List.mem_product.mp hab
    exact A.mul_mem (h _ ha) (ih (subset_span hb))

theorem powers_stable (t : ℕ) (h : space (powers x (t+1)) ≤ space (powers x t)) :
    (Algebra.adjoin K {a | a ∈ x}).toSubmodule ≤ space (powers x t) := by
  apply le_trans _ (productStabilizer_le (powers_one x t))
  apply Subalgebra.toSubmodule.monotone
  apply Algebra.adjoin_le
  intro a ha
  change ∀ b ∈ space (powers x t), a*b ∈ space (powers x t)
  intro b hb
  induction hb using Submodule.span_induction with
  | mem b hb =>
    apply h
    rw [powers,(prune_spec _).2]
    exact subset_span (List.mem_append_right _
      (List.mem_map.mpr ⟨(a,b),List.mem_product.mpr ⟨ha,hb⟩,rfl⟩))
  | zero => simp
  | add b c _ _ hb hc => rw [mul_add]; exact add_mem hb hc
  | smul r b _ hb => rw [mul_smul_comm]; exact smul_mem _ _ hb

theorem powers_progress (t : ℕ) :
    (Algebra.adjoin K {a | a ∈ x}).toSubmodule ≤ space (powers x t) ∨
    t ≤ finrank K (space (powers x t)) := by
  induction t with
  | zero => exact .inr (Nat.zero_le _)
  | succ t ih =>
    have h := powers_step x t
    by_cases he : space (powers x (t+1)) ≤ space (powers x t)
    · exact .inl ((powers_stable x t he).trans h)
    exact ih.imp (fun e => e.trans h)
      (fun e => Nat.succ_le_of_lt (e.trans_lt (finrank_lt_finrank_of_lt (lt_of_le_not_ge h he))))

def generate := powers x (j*j+1)

theorem generate_eq : space (generate x) = (Algebra.adjoin K {a | a ∈ x}).toSubmodule := by
  refine le_antisymm (powers_le x _ (fun a ha => Algebra.subset_adjoin ha)) ?_
  apply (powers_progress x (j*j+1)).resolve_right
  intro h
  have hf := h.trans (space (powers x (j*j+1))).finrank_le
  rw [finrank_matrix,Fintype.card_fin,finrank_self,Nat.mul_one] at hf
  omega

theorem generate_size : (generate x).length ≤ j*j := (prune_spec _).1

end TTOrder.Prepare
