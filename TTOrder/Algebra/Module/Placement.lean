module

public import TTOrder.Algebra.Module.Groups
public import TTOrder.Algebra.Open.Budget

/-! Evaluate a cut with left and right frozen groups and a third group
of blocks to be varied. All other axes retain their cut positions. -/

@[expose] public section
namespace TTOrder.Product

open Module Submodule

variable {I K : Type} [Fintype I] [DecidableEq I] [Field K] {n : I → ℕ}
  {T : Tensor K n} {C D Q : Finset I} {k : ℕ} {F J : Finset (Finset I)}
  {S : Subalgebra K (Matrix (Fin k) (Fin k) K)} {p : Pivot T C D k}

structure Placement (T : Tensor K n) (C D : Finset I) (k : ℕ)
    (J : Finset (Finset I)) (Q : Finset I) where
  left : Group T C D k J
  right : Group T C D k J
  opened : Group T C D k J
  hl : left.axes ⊆ Q
  hr : Disjoint right.axes Q
  dl : Disjoint opened.axes left.axes
  dr : Disjoint opened.axes right.axes

namespace Placement

variable (w : Placement T C D k J Q)

def allAxes := w.left.axes ∪ w.opened.axes ∪ w.right.axes

theorem split (p : Pivot T C D k) (z : Covectors K n) :
    p.F z = p.factor w.left.axes z * p.factor w.opened.axes z * p.factor w.right.axes z *
      p.F (splice w.allAxes p.base z) := by
  let a := splice w.left.axes p.base z
  let b := splice w.opened.axes p.base a
  have ha : p.factor w.opened.axes a = p.factor w.opened.axes z :=
    p.congr_factor fun i hi => by simp [a,splice,Finset.disjoint_left.mp w.dl hi]
  have hb : p.factor w.right.axes b = p.factor w.right.axes z := by
    apply p.congr_factor
    intro i hi
    have hn : i ∉ w.left.axes := fun h => Finset.disjoint_left.mp w.hr hi (w.hl h)
    simp [a,b,splice,Finset.disjoint_right.mp w.dr hi,hn]
  have he : splice w.right.axes p.base b = splice w.allAxes p.base z := by
    funext i
    by_cases hi : i ∈ w.left.axes <;> by_cases ho : i ∈ w.opened.axes <;>
      by_cases hr : i ∈ w.right.axes <;> simp [a,b,splice,allAxes,hi,ho,hr]
  rw [w.left.isolate p z,w.opened.isolate p a,w.right.isolate p b,ha,hb,he,
    Matrix.mul_assoc,Matrix.mul_assoc]

/-- Separate coordinates for the outside entries and the residual factors.
The extra base label gives simultaneous access to the identity specialization. -/
abbrev Labels (n : I → ℕ) := ∀ i, Option (Fin (n i))
abbrev Side (n : I → ℕ) := Coord n × Labels n
abbrev Index (n : I → ℕ) := Coord n × Side n

def rest (p : Pivot T C D k) (x : Labels n) : Covectors K n :=
  fun i => (x i).elim (p.base i) (fun v u => if u = v then 1 else 0)

noncomputable def background (p : Pivot T C D k) (x y : Labels n) :=
  p.F (splice w.allAxes p.base (splice Q (rest p x) (rest p y)))

theorem background_base (p : Pivot T C D k) : w.background p (fun _ => none) (fun _ => none) = 1 := by
  change p.F (splice w.allAxes p.base (splice Q p.base p.base)) = 1
  simp

noncomputable def test (h : UniformFamily p.V F J S) (a : S) :
    Matrix (Index n) (Index n) K :=
  letI : CommRing S := h.commRing
  Frozen.matrix (p.context S Q (w.background p))
    (fun x => w.left.value h (point K x)) (fun y => w.right.value h (point K y)) a

def rows (p : Pivot T C D k) (u : Covectors K n) (x : Index n) :=
  splice (C ∪ D) (point K x.2.1)
    (splice w.left.axes (point K x.1) (splice w.opened.axes u (rest p x.2.2)))

def cols (p : Pivot T C D k) (v : Covectors K n) (y : Index n) :=
  splice (C ∪ D) (point K y.2.1)
    (splice w.right.axes (point K y.1) (splice w.opened.axes v (rest p y.2.2)))

theorem test_entry (h : UniformFamily p.V F J S) (hc : cutRank T C ≤ k)
    (hd : cutRank T D ≤ k) (u v : Covectors K n) (x y : Index n) :
    w.test h (w.opened.value h (splice Q u v)) x y =
      Oracle.scalar T (splice Q (w.rows p u x) (w.cols p v y)) := by
  let a := patch Q x.2.1 y.2.1
  let l : Cells n C := fun i => a i
  let r : Cells n D := fun i => a i
  let z := splice Q
    (splice w.left.axes (point K x.1) (splice w.opened.axes u (rest p x.2.2)))
    (splice w.right.axes (point K y.1) (splice w.opened.axes v (rest p y.2.2)))
  have he : splice Q (w.rows p u x) (w.cols p v y) =
      splice (C ∪ D) (weight C l (weight D r 0)) z := by
    funext i j
    by_cases hq : i ∈ Q <;> by_cases h₁ : i ∈ C <;> by_cases h₂ : i ∈ D <;>
      simp [rows,cols,z,splice,hq,h₁,h₂,point,weight,l,r,a,patch]
  have hl : p.factor w.left.axes z = p.factor w.left.axes (point K x.1) :=
    p.congr_factor fun i hi => by simp [z,splice,w.hl hi,hi]
  have hr : p.factor w.right.axes z = p.factor w.right.axes (point K y.1) :=
    p.congr_factor fun i hi => by simp [z,splice,Finset.disjoint_left.mp w.hr hi,hi]
  have ho : p.factor w.opened.axes z = p.factor w.opened.axes (splice Q u v) := by
    apply p.congr_factor
    intro i hi
    simp [z,splice,hi,Finset.disjoint_left.mp w.dl hi,Finset.disjoint_left.mp w.dr hi]
  have hg : splice w.allAxes p.base z =
      splice w.allAxes p.base (splice Q (rest p x.2.2) (rest p y.2.2)) := by
    funext i
    by_cases hi : i ∈ w.allAxes
    · simp [splice,hi]
    have h₁ : i ∉ w.left.axes := fun h => hi (by simp [allAxes,h])
    have h₂ : i ∉ w.right.axes := fun h => hi (by simp [allAxes,h])
    have h₃ : i ∉ w.opened.axes := fun h => hi (by simp [allAxes,h])
    simp [z,splice,hi,h₁,h₂,h₃]
  rw [he,observe_contract T p.disj,observe_coordinate _ p.disj]
  change _ = p.A z l r
  rw [p.restore hc hd,w.split p z,hl,hr,ho,hg,← Matrix.mul_assoc]
  rfl

end Placement
end TTOrder.Product
