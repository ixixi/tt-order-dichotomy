module

public import TTOrder.Upper.Selection.Orders
public import TTOrder.Upper.Window.Persistence

/-! Relate the selected type to a frozen context, using the same
coefficient array as the actual tensor cut. -/

@[expose] public section
namespace TTOrder.Selection

open Product Module Frozen

variable {I K : Type} [DecidableEq I] [Fintype I] [Field K] {n : I → ℕ}
  {T : Tensor K n} {L R S B Q P : Finset I} {F E : Finset (Finset I)}

section General

variable {C D : Finset I} {k : ℕ} {A : Subalgebra K (Matrix (Fin k) (Fin k) K)}
  {p : Pivot T C D k} {H : Finset (Finset I)} (hf : UniformFamily p.V H F A)

def AtCut (E : Finset (Finset I)) (Q : Finset I) (τ : Kind K A) : Prop :=
  letI : CommRing A := hf.commRing
  let f := Window.context p A E Q
  Realizes (M := space f) (action f) τ

theorem block_eq_group (hb : B ∈ F) (g : Group T C D k F) (he : g.axes = B) (Q : Finset I) :
    block hf B Q = fun x y => g.value hf (splice Q (Placement.rest p x) (Placement.rest p y)) := by
  funext x y
  apply Subtype.ext
  rw [block_val hf hb]
  change _ = p.factor g.axes _
  rw [he]

theorem placement_rank (v : Placement T C D k F Q)
    (hc : cutRank T C ≤ k) (hd : cutRank T D ≤ k) (a : Coord n)
    (hl : v.left.xs.length = spanningSize (finrank K A))
    (hr : v.right.xs.length = spanningSize (finrank K A))
    (hb : B ∈ F) (he : v.opened.axes = B) (τ : Kind K A)
    (ht : letI : CommRing A := hf.commRing
          let f := p.context A Q (v.background p)
          Realizes (M := space f) (action f) τ) :
    cutRank T Q = test hf B τ Q := by
  let : CommRing A := hf.commRing
  let f := p.context A Q (v.background p)
  have eq := frozen_rank f ht (block hf B Q)
  rw [block_eq_group hf hb v.opened he] at eq
  unfold test
  rw [block_eq_group hf hb v.opened he]
  exact (v.open_rank hf hc hd a hl hr).trans eq

/-- Moving only axes of an already specialized block leaves every
entry of the background and the two outer index restrictions unchanged. -/
theorem context_eq (p : Pivot T C D k) (A : Subalgebra K (Matrix (Fin k) (Fin k) K))
    (hb : B ∈ E) (ht : Tight T C D k B) (h : Q \ B = P \ B) :
    Window.context p A E Q = Window.context p A E P := by
  have eq (i : I) (hi : i ∉ B) : i ∈ Q ↔ i ∈ P := by
    simpa [hi] using (show i ∈ Q \ B ↔ i ∈ P \ B from h ▸ Iff.rfl)
  funext x y
  apply LinearMap.ext
  intro a
  have hl : (fun i : ↥C => patch Q x.1 y.1 i) = (fun i : ↥C => patch P x.1 y.1 i) := by
    funext i
    simp [patch,eq i (Finset.disjoint_left.mp ht.left i.property)]
  have hr : (fun i : ↥D => patch Q x.1 y.1 i) = (fun i : ↥D => patch P x.1 y.1 i) := by
    funext i
    simp [patch,eq i (Finset.disjoint_right.mp ht.right i.property)]
  have hz : splice (E.biUnion id) p.base (splice Q (Placement.rest p x.2) (Placement.rest p y.2)) =
      splice (E.biUnion id) p.base (splice P (Placement.rest p x.2) (Placement.rest p y.2)) := by
    funext i
    by_cases hi : i ∈ B
    · have hm : i ∈ E.biUnion id := Finset.mem_biUnion.mpr ⟨B,hb,hi⟩
      simp only [splice, hm,ite_true]
    simp [splice,eq i hi]
  simp only [Window.context,Pivot.context,LinearMap.coe_mk,AddHom.coe_mk,hl,hr,hz]

end General

variable {p : Pivot T (outer T L R S) Sᶜ (cutRank T S)}
  {A : Subalgebra K (Matrix (Fin (cutRank T S)) (Fin (cutRank T S)) K)}
  (hf : UniformFamily p.V (family T L R S) F A)

theorem block_eq_value (hb : B ∈ F) (Q : Finset I) :
    block hf B Q = Window.value hf hb Q := by
  funext x y
  exact Subtype.ext (block_val hf hb _ _ _)

theorem test_frozen {τ : Kind K A} (ht : AtCut hf E Q τ) (hb : B ∈ F) :
    letI : CommRing A := hf.commRing
    let f := Window.context p A E Q
    (blocks fun x y => coordinates f (Window.value hf hb Q x y)).rank = test hf B τ Q := by
  let : CommRing A := hf.commRing
  unfold test
  rw [block_eq_value hf hb]
  exact frozen_rank (Window.context p A E Q) ht _

end TTOrder.Selection
