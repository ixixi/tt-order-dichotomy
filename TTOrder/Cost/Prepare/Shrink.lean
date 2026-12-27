module

public import TTOrder.Cost.Prepare.Matrix

/-! Sublist compression preserves an entire span, including its
images under subsequent linear maps. -/

@[expose] public section
namespace TTOrder.Prepare
open Module Submodule Elimination

variable {K X : Type} [Field K] [DecidableEq K] [Fintype X] {j : ℕ}

def shrink (cols : List X) (l : List (X → K)) :=
  let y := select cols (l.map fun x => (x,()))
  (y.1.map Prod.fst,y.2)

theorem shrink_spec (cols : List X) (l : List (X → K))
    (hc : ∀ i, i ∈ cols) (hl : cols.length = Fintype.card X) :
    (shrink cols l).1 ⊆ l ∧
    (shrink cols l).1.length ≤ Fintype.card X ∧
    (shrink cols l).2 ≤ cost l.length (Fintype.card X) ∧
    ∀ x ∈ l, x ∈ span K {v | v ∈ (shrink cols l).1} := by
  obtain ⟨h,h₁,h₂,h₃⟩ := selection cols (l.map fun x => (x,())) hc hl
  rw [List.length_map] at h₂
  unfold shrink
  dsimp only
  rw [List.length_map]
  refine ⟨?_,h₁,h₂,?_⟩
  · intro x hx
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hx
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp (h _ ha)
    exact hy
  intro x hx
  by_contra he
  obtain ⟨f,hf,hf'⟩ := exists_dual_map_eq_bot_of_notMem he inferInstance
  apply hf
  refine h₃ f ?_ (x,()) (List.mem_map.mpr ⟨x,hx,rfl⟩)
  intro a ha
  change f a.1 ∈ (⊥ : Submodule K K)
  rw [← hf']
  exact mem_map_of_mem (subset_span (List.mem_map.mpr ⟨a,ha,rfl⟩))

def unflatten : (Fin j × Fin j → K) →ₗ[K] Mat K j where
  toFun x := Matrix.of fun a b => x (a,b)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def prune (x : List (Mat K j)) :=
  (shrink (List.finRange j ×ˢ List.finRange j) (x.map flattenMap)).1.map unflatten

theorem prune_spec (x : List (Mat K j)) :
    (prune x).length ≤ j*j ∧ space (prune x) = space x := by
  let cols := List.finRange j ×ˢ List.finRange j
  obtain ⟨h,h₁,_,h₂⟩ := shrink_spec cols (x.map flattenMap)
    (by simp [cols]) (by simp [cols,List.length_product])
  refine ⟨?_,le_antisymm ?_ ?_⟩
  · simpa [prune] using h₁
  · rw [space,span_le]
    intro a ha
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp ha
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp (h hy)
    exact subset_span hb
  · rw [space,span_le]
    intro a ha
    have hh := h₂ (flattenMap a) (List.mem_map.mpr ⟨a,ha,rfl⟩)
    have hm : unflatten (flattenMap a) ∈
        (span K {v | v ∈ (shrink cols (x.map flattenMap)).1}).map unflatten :=
      mem_map_of_mem hh
    rw [map_span] at hm
    apply (span_mono _ : span K _ ≤ space (prune x)) hm
    rintro _ ⟨b,hb,rfl⟩
    exact List.mem_map.mpr ⟨_,hb,rfl⟩

end TTOrder.Prepare
