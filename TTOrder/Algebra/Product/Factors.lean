module

public import TTOrder.Algebra.Product.Pivot

/-! Extraction of individual factors, in any order. Only matrices from
distinct blocks are asserted to commute. -/

@[expose] public section
namespace TTOrder.Product

variable {I K : Type} [Fintype I] [DecidableEq I] [Field K] {n : I → ℕ}
  {T : Tensor K n} {C D B E : Finset I} {k : ℕ}

/-- A whole block can join C without increasing the rank. -/
structure Tight (T : Tensor K n) (C D : Finset I) (k : ℕ) (B : Finset I) : Prop where
  left : Disjoint C B
  right : Disjoint B D
  rank : cutRank T (C ∪ B) ≤ k

namespace Pivot

variable (p : Pivot T C D k)

/-- Isolate B, leaving all other evaluations unconstrained. -/
theorem isolate (hb : Tight T C D k B) (z w : Covectors K n) :
    p.F (splice B z w) = p.factor B z * p.F (splice B p.base w) := by
  have e (u v : Covectors K n) : p.F (splice (C ∪ B) u v) = p.F (splice B u v) := by
    apply p.congr_F
    intro i hi _
    simp [splice, hi]
  have h := p.split_F Finset.subset_union_left
    (Finset.disjoint_union_left.mpr ⟨p.disj, hb.right⟩) hb.rank z w
  rw [e,e,e] at h
  exact h

theorem extract (hb : Tight T C D k B) (hd : Disjoint B E) (z : Covectors K n) :
    p.factor (B ∪ E) z = p.factor B z * p.factor E z := by
  have he : splice B z (splice E z p.base) = splice (B ∪ E) z p.base := by
    funext i
    by_cases hi : i ∈ B <;> simp [splice,hi]
  have he' : splice B p.base (splice E z p.base) = splice E z p.base := by
    funext i
    by_cases hi : i ∈ B
    · simp [splice,hi,Finset.disjoint_left.mp hd hi]
    · simp [splice,hi]
  simpa only [he,he',factor] using p.isolate hb z (splice E z p.base)

theorem commute (hb : Tight T C D k B) (he : Tight T C D k E)
    (hd : Disjoint B E) (z w : Covectors K n) :
    Commute (p.factor B z) (p.factor E w) := by
  have h₁ : p.factor B (splice B z w) = p.factor B z :=
    p.congr_factor fun i hi => by simp [splice,hi]
  have h₂ : p.factor E (splice B z w) = p.factor E w :=
    p.congr_factor fun i hi => by simp [splice,Finset.disjoint_right.mp hd hi]
  change _ * _ = _ * _
  rw [← h₁, ← h₂, ← p.extract hb hd, ← p.extract he hd.symm, Finset.union_comm]

/-- Coefficient space, described first as the span of product evaluations. -/
noncomputable def V (B : Finset I) : Submodule K (Matrix (Fin k) (Fin k) K) :=
  Submodule.span K (Set.range (p.factor B))

theorem factor_mem (B : Finset I) (z : Covectors K n) : p.factor B z ∈ p.V B :=
  Submodule.subset_span ⟨z,rfl⟩

theorem identity_mem (B : Finset I) : 1 ∈ p.V B :=
  p.factor_base B ▸ p.factor_mem B p.base

theorem commute_space (hb : Tight T C D k B) (he : Tight T C D k E)
    (hd : Disjoint B E) (X : Matrix (Fin k) (Fin k) K) (hx : X ∈ p.V B)
    (Y : Matrix (Fin k) (Fin k) K) (hy : Y ∈ p.V E) : Commute X Y := by
  induction hx using Submodule.span_induction with
  | zero => exact Commute.zero_left _
  | add _ _ _ _ ha hb => exact ha.add_left hb
  | smul t _ _ ha => exact ha.smul_left t
  | mem x h =>
    obtain ⟨z,rfl⟩ := h
    induction hy using Submodule.span_induction with
    | zero => exact Commute.zero_right _
    | add _ _ _ _ ha hb => exact ha.add_right hb
    | smul t _ _ ha => exact ha.smul_right t
    | mem y h => obtain ⟨w,rfl⟩ := h; exact p.commute hb he hd z w

/-- Even with repeated coefficient spaces, blocks are indexed by their
disjoint axis sets. Their product is an ordinary ordered list product. -/
theorem product (xs : List (Finset I)) (ht : ∀ B ∈ xs, Tight T C D k B)
    (hd : xs.Pairwise Disjoint) (z : Covectors K n) :
    p.factor (xs.toFinset.biUnion id) z = (xs.map (fun B => p.factor B z)).prod := by
  induction xs with
  | nil =>
    have hz : splice ∅ z p.base = p.base := by funext i; simp [splice]
    simp [factor,hz]
  | cons B xs ih =>
    obtain ⟨hbx,hxs⟩ := List.pairwise_cons.mp hd
    have hdis : Disjoint B (xs.toFinset.biUnion id) := by
      apply Finset.disjoint_left.mpr
      intro i hi hi'
      obtain ⟨E,hE,hie⟩ := Finset.mem_biUnion.mp hi'
      exact Finset.disjoint_left.mp (hbx E (List.mem_toFinset.mp hE)) hi hie
    rw [List.toFinset_cons, Finset.biUnion_insert, id_eq, p.extract (ht _ List.mem_cons_self) hdis,
      ih (fun E hE => ht E (List.mem_cons_of_mem _ hE)) hxs, List.map_cons, List.prod_cons]

theorem representation (hc : cutRank T C ≤ k) (hd : cutRank T D ≤ k)
    (xs : List (Finset I)) (ht : ∀ B ∈ xs, Tight T C D k B)
    (hdis : xs.Pairwise Disjoint)
    (hcover : ∀ i, i ∉ C → i ∉ D → ∃ B ∈ xs, i ∈ B) (z : Covectors K n) :
    p.A z = p.U * (xs.map (fun B => p.factor B z)).prod * p.W := by
  rw [p.restore hc hd, ← p.product xs ht hdis]
  congr 2
  apply p.congr_F
  intro i hi hj
  obtain ⟨B,hb,hi'⟩ := hcover i hi hj
  have hm : i ∈ xs.toFinset.biUnion id := Finset.mem_biUnion.mpr ⟨B,List.mem_toFinset.mpr hb,hi'⟩
  simp [splice,hm]

end Pivot
end TTOrder.Product
