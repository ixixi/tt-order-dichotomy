module

public import TTOrder.Algebra.Module

/-! Block coefficients at a cut with the optional base label on each side. -/

@[expose] public section
namespace TTOrder.Selection

open Product Product.Placement

variable {I K : Type} [Fintype I] [DecidableEq I] [Field K]
  {n : I → ℕ} {T : Tensor K n} {C D : Finset I} {k : ℕ}
  {p : Pivot T C D k} {H F : Finset (Finset I)}
  {A : Subalgebra K (Matrix (Fin k) (Fin k) K)}
  (hf : UniformFamily p.V H F A)

/-- Only members of F are tested. Extending by one makes the table a
function on all finite sets of axes, independent of membership proofs. -/
noncomputable def block (B Q : Finset I) (x y : Labels n) : A :=
  if hb : B ∈ F then
    ⟨p.factor B (splice Q (rest p x) (rest p y)), hf.contains B hb (p.factor_mem _ _)⟩
  else 1

theorem block_val {B : Finset I} (hb : B ∈ F) (Q : Finset I) (x y : Labels n) :
    (block hf B Q x y).val = p.factor B (splice Q (rest p x) (rest p y)) := by
  simp [block,hb]

theorem block_base (B Q : Finset I) :
    block hf B Q (fun _ => none) (fun _ => none) = 1 := by
  by_cases hb : B ∈ F
  · apply Subtype.ext
    rw [block_val hf hb]
    change p.factor B (splice Q p.base p.base) = 1
    simp
  simp [block,hb]

theorem block_inter (B Q : Finset I) :
    block hf B (B ∩ Q) = block hf B Q := by
  by_cases hb : B ∈ F
  · funext x y
    apply Subtype.ext
    rw [block_val hf hb,block_val hf hb]
    exact p.congr_factor fun i hi => by simp [splice,hi]
  funext x y
  simp [block,hb]

theorem block_flip (B Q : Finset I) :
    block hf B (B \ Q) = Function.swap (block hf B Q) := by
  by_cases hb : B ∈ F
  · funext x y
    apply Subtype.ext
    rw [Function.swap,block_val hf hb,block_val hf hb]
    exact p.congr_factor fun i hi => by by_cases h : i ∈ Q <;> simp [splice,hi,h]
  funext x y
  simp [block,hb,Function.swap]

end TTOrder.Selection
