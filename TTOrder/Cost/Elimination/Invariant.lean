module

public import TTOrder.Cost.Elimination.Scan

/-! Elimination keeps the residuals equal to the original rows modulo
the span of the pivot rows. Projection onto the pivot columns is
injective on that span. Both statements refer to the original rows,
so the size analysis does not iterate an estimate for division. -/

@[expose] public section
namespace TTOrder.Elimination

variable {K X L : Type} [Field K] [DecidableEq X] [Fintype X] [DecidableEq K]
  {P : Finset (X → K)} {J : Finset X} {A : (X → K) → Prop}
  {W V : List (Work K X L)}

structure Stage (A : (X → K) → Prop) (P : Finset (X → K)) (J : Finset X)
    (W : List (Work K X L)) : Prop where
  pivots : ∀ x ∈ P, A x
  originals : ∀ v ∈ W, A v.2.1
  zeroes : ∀ v ∈ W, ∀ i ∈ J, v.1 i = 0
  residual : ∀ v ∈ W, v.2.1 - v.1 ∈ Submodule.span K (P : Set (X → K))
  injective : ∀ z ∈ Submodule.span K (P : Set (X → K)), (∀ i ∈ J, z i = 0) → z = 0

omit [Fintype X] [DecidableEq X] [DecidableEq K] in
theorem initial {B : List (Record K X L)} (ha : ∀ x ∈ B, A x.1) :
    Stage A ∅ ∅ (B.map start) := by
  constructor
  · simp
  · intro v hv
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hv
    exact ha x hx
  · simp
  · intro v hv
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp hv
    simp [start]
  intro z hz _
  simpa using hz

theorem Stage.update (h : Stage A P J W) {i : X} {u : Work K X L}
    (he : choose i W = some u) :
    Stage A (insert u.2.1 P) (insert i J) (W.map (clear i u)) := by
  obtain ⟨hu,hn⟩ := choose_some he
  let S := Submodule.span K (P : Set (X → K))
  let S' := Submodule.span K (↑(insert u.2.1 P) : Set (X → K))
  have hS : S ≤ S' := Submodule.span_mono (by
    intro x hx
    exact Finset.mem_insert_of_mem hx)
  have hu' : u.1 ∈ S' := by
    have hmem : u.2.1 ∈ S' := Submodule.subset_span (Finset.mem_insert_self _ _)
    simpa using S'.sub_mem hmem (hS (h.residual u hu))
  constructor
  · intro x hx
    rcases Finset.mem_insert.mp hx with rfl|hx
    · exact h.originals _ hu
    exact h.pivots _ hx
  · intro x hx
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
    exact h.originals y hy
  · intro x hx j hj
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
    rcases Finset.mem_insert.mp hj with rfl|hj
    · exact clear_zero hn _
    simp [clear,h.zeroes y hy _ hj,h.zeroes u hu _ hj]
  · intro x hx
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
    change y.2.1 - (y.1 - _) ∈ S'
    rw [sub_sub_eq_add_sub,add_sub_right_comm]
    exact S'.add_mem (hS (h.residual _ hy)) (S'.smul_mem _ hu')
  intro z hz hj
  rw [Finset.coe_insert] at hz
  obtain ⟨a,y,hy,hyz⟩ := Submodule.mem_span_insert.mp hz
  have hz' : z - a • u.1 ∈ S := by
    rw [hyz,add_sub_right_comm,← smul_sub]
    exact S.add_mem (S.smul_mem _ (h.residual _ hu)) hy
  have hzero : z - a • u.1 = 0 := by
    refine h.injective _ hz' (fun k hk => ?_)
    simp [hj k (Finset.mem_insert_of_mem hk),h.zeroes u hu _ hk]
  have hza := sub_eq_zero.mp hzero
  have hm : a * u.1 i = 0 := by
    have hi := hj i (Finset.mem_insert_self _ _)
    rw [hza] at hi
    exact hi
  rw [hza,(mul_eq_zero.mp hm).resolve_right hn,zero_smul]

/-- A work matrix occurring at any depth in the given concrete scan. -/
inductive During : List X → List (Work K X L) → List (Work K X L) → Prop
  | now {cols : List X} {W} : During cols W W
  | skip {cols : List X} {W V i} (h : choose i W = none)
      (tail : During cols W V) : During (i::cols) W V
  | step {cols : List X} {W V i u} (h : choose i W = some u)
      (tail : During cols (W.map (clear i u)) V) : During (i::cols) W V

theorem During.stage {cols : List X} (t : During cols W V) (h : Stage A P J W) :
    ∃ Q U, Stage A Q U V := by
  induction t generalizing P J with
  | now => exact ⟨_,_,h⟩
  | skip _ _ ih => exact ih h
  | step hp _ ih => exact ih (h.update hp)

end TTOrder.Elimination
