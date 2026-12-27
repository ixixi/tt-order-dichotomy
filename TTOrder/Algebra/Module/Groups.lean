module

public import TTOrder.Algebra.Module.Context

/-! A disjoint list of selected blocks can be isolated as a single
factor. At a frozen group of the prescribed size even coordinate inputs
span the entire chosen algebra. -/

@[expose] public section
namespace TTOrder.Product

open Module Submodule

variable {I K : Type} [Fintype I] [DecidableEq I] [Field K] {n : I → ℕ}
  {T : Tensor K n} {C D : Finset I} {k : ℕ} {F J : Finset (Finset I)}
  {S : Subalgebra K (Matrix (Fin k) (Fin k) K)}

structure Group (T : Tensor K n) (C D : Finset I) (k : ℕ) (J : Finset (Finset I)) where
  xs : List (Finset I)
  nodup : xs.Nodup
  pairwise : xs.Pairwise Disjoint
  inside : ∀ B ∈ xs, B ∈ J
  tight : ∀ B ∈ xs, Tight T C D k B

namespace Group

variable (g : Group T C D k J)

def axes : Finset I := g.xs.toFinset.biUnion id

omit [Fintype I] in
theorem subset {B : Finset I} (hb : B ∈ g.xs) : B ⊆ g.axes :=
  fun _ hi => Finset.mem_biUnion.mpr ⟨B,List.mem_toFinset.mpr hb,hi⟩

omit [Fintype I] in
theorem outside : Disjoint g.axes (C ∪ D) := by
  apply Finset.disjoint_left.mpr
  intro i hi hj
  obtain ⟨B,hb,hi⟩ := Finset.mem_biUnion.mp hi
  have ht := g.tight B (List.mem_toFinset.mp hb)
  exact Finset.disjoint_left.mp (Finset.disjoint_union_right.mpr ⟨ht.left.symm,ht.right⟩) hi hj

private theorem isolate_list (p : Pivot T C D k) (xs : List (Finset I))
    (ht : ∀ B ∈ xs, Tight T C D k B) (hp : xs.Pairwise Disjoint) (z : Covectors K n) :
    p.F z = p.factor (xs.toFinset.biUnion id) z *
      p.F (splice (xs.toFinset.biUnion id) p.base z) := by
  induction xs generalizing z with
  | nil =>
    have he (v w : Covectors K n) : splice ∅ v w = w := by funext i; simp [splice]
    simp [Pivot.factor,he]
  | cons B xs ih =>
    let U := xs.toFinset.biUnion id
    obtain ⟨hb,hs⟩ := List.pairwise_cons.mp hp
    have he : Disjoint B U := by
      refine Finset.disjoint_left.mpr ?_
      intro i hi hj
      obtain ⟨E,he,hi'⟩ := Finset.mem_biUnion.mp hj
      exact Finset.disjoint_left.mp (hb E (List.mem_toFinset.mp he)) hi hi'
    have h₁ : p.factor U (splice B p.base z) = p.factor U z :=
      p.congr_factor fun i hi => by simp [splice,Finset.disjoint_right.mp he hi]
    have h₂ : splice U p.base (splice B p.base z) = splice (B ∪ U) p.base z := by
      funext i
      by_cases h : i ∈ B <;> by_cases hu : i ∈ U <;> simp [splice,h,hu]
    have eq := p.isolate (ht B List.mem_cons_self) z z
    rw [splice_self,ih (fun E h => ht E (List.mem_cons_of_mem _ h)) hs (splice B p.base z),h₁,h₂] at eq
    rw [List.toFinset_cons,Finset.biUnion_insert,id_eq,p.extract (ht B List.mem_cons_self) he,
      Matrix.mul_assoc]
    exact eq

theorem isolate (p : Pivot T C D k) (z : Covectors K n) :
    p.F z = p.factor g.axes z * p.F (splice g.axes p.base z) :=
  isolate_list p g.xs g.tight g.pairwise z

noncomputable def value {p : Pivot T C D k} (h : UniformFamily p.V F J S)
    (z : Covectors K n) : S :=
  ⟨p.factor g.axes z,by
    rw [axes,p.product g.xs g.tight g.pairwise]
    apply S.list_prod_mem
    intro a ha
    obtain ⟨B,hb,rfl⟩ := List.mem_map.mp ha
    exact h.contains _ (g.inside _ hb) (p.factor_mem _ _)⟩

omit [Fintype I] in
private theorem compatible (xs : List (Finset I)) (hp : xs.Pairwise Disjoint)
    (a : Coord n) (x : ∀ B, Cells n B) :
    ∃ z : Coord n, ∀ B ∈ xs, ∀ i : {i // i ∈ B}, z i = x B i := by
  induction xs with
  | nil => exact ⟨a,by simp⟩
  | cons B xs ih =>
    obtain ⟨hb,hs⟩ := List.pairwise_cons.mp hp
    obtain ⟨z,hz⟩ := ih hs
    refine ⟨fun i => if hi : i ∈ B then x B ⟨i,hi⟩ else z i,?_⟩
    intro E he i
    rcases List.mem_cons.mp he with rfl | he
    · simp [i.property]
    · simp [Finset.disjoint_right.mp (hb E he) i.property,hz E he i]

theorem span_points {p : Pivot T C D k} (h : UniformFamily p.V F J S)
    (a : Coord n) (hn : g.xs.length = spanningSize (finrank K S)) :
    span K (Set.range fun x => g.value h (point K x)) = ⊤ := by
  obtain ⟨v,hv,he⟩ := p.frozen_span h a g.nodup g.inside hn g.tight
  apply top_unique
  rw [← hv]
  apply span_mono
  rintro _ ⟨x,rfl⟩
  obtain ⟨z,hz⟩ := compatible g.xs g.pairwise a x
  refine ⟨z,Subtype.ext ?_⟩
  change p.factor g.axes (point K z) = (v x).val
  rw [he,axes,p.product g.xs g.tight g.pairwise]
  congr 1
  apply List.map_congr_left
  intro B hb
  apply p.congr_F
  intro i _ _
  funext u
  by_cases hi : i ∈ B
  · have hx : z i = x B ⟨i,hi⟩ := hz B hb ⟨i,hi⟩
    simp [splice,point,weight,hi,hx]
  · simp [splice,weight,hi]

end Group
end TTOrder.Product
