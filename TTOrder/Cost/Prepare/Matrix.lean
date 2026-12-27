module

public import TTOrder.Cost.Prepare.Rank

/-! Span dimensions, inclusion and commutation are decided on finite
lists of small matrices. -/

@[expose] public section
namespace TTOrder.Prepare
open Module Submodule Elimination

abbrev Mat (K : Type) (j : ℕ) := Matrix (Fin j) (Fin j) K

variable {K : Type} [Field K] {j : ℕ}

def space (x : List (Mat K j)) := span K {a | a ∈ x}

def flattenMap : Mat K j →ₗ[K] (Fin j × Fin j → K) where
  toFun a := fun i => a i.1 i.2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem flatten_injective :
    Function.Injective (flattenMap : Mat K j →ₗ[K] (Fin j × Fin j → K)) := by
  intro a b h
  exact Matrix.ext (fun i j => congrFun h (i,j))

theorem commute_span {a : Mat K j} {x : List (Mat K j)}
    (h : ∀ b ∈ x, Commute a b) (y : Mat K j) (hy : y ∈ space x) : Commute a y := by
  induction hy using Submodule.span_induction with
  | mem b hb => exact h b hb
  | zero => exact Commute.zero_right _
  | add b c _ _ hb hc => exact hb.add_right hc
  | smul r b _ hb =>
    change a * (r • b) = (r • b) * a
    rw [mul_smul_comm,smul_mul_assoc,hb.eq]

variable [DecidableEq K]

def central (x : List (Mat K j)) :=
  x.all fun a => x.all fun b => decide (a*b = b*a)

theorem central_iff (x : List (Mat K j)) :
    central x = true ↔ ∀ a ∈ space x, ∀ b ∈ space x, Commute a b := by
  simp only [central,List.all_eq_true,decide_eq_true_eq]
  constructor
  · intro h a ha b hb
    exact (commute_span (fun u hu => commute_span (h u hu) b hb |>.symm) a ha).symm
  · exact fun h a ha b hb => (h a (subset_span ha) b (subset_span hb)).eq

def dimension (x : List (Mat K j)) :=
  (select (List.finRange j ×ˢ List.finRange j)
    (x.map fun a => (flattenMap a,()))).1.length

theorem dimension_eq (x : List (Mat K j)) : dimension x = finrank K (space x) := by
  have ht : (space x).map flattenMap =
      span K {v | ∃ a ∈ x.map (fun a => (flattenMap a,())), v = a.1} := by
    rw [space,map_span]
    congr 1
    ext v
    simp [eq_comm]
  rw [dimension,select_rank _ _ (by simp),← ht]
  exact (Submodule.equivMapOfInjective _ flatten_injective _).finrank_eq.symm

def contains (x y : List (Mat K j)) := decide (dimension (x ++ y) ≤ dimension x)

theorem contains_iff (x y : List (Mat K j)) : contains x y = true ↔ space y ≤ space x := by
  have he : space (x ++ y) = space x ⊔ space y := by
    rw [space,space,space,← span_union]
    congr 1
    ext
    simp
  rw [contains,decide_eq_true_eq,dimension_eq,dimension_eq,he]
  exact ⟨fun h => sup_le_iff.mp (eq_of_le_of_finrank_le le_sup_left h).ge |>.2,
    fun h => finrank_mono (sup_le le_rfl h)⟩

end TTOrder.Prepare
