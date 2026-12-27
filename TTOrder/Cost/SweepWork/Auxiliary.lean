module

public import TTOrder.Cost.SweepWork.Cut
public import TTOrder.Cost.Auxiliary

/-! Application to the actual size-three auxiliary train. The charge
starts with the given auxiliary cores and query. Neither constructing
the action nor building the tree is included here. -/

@[expose] public section
namespace TTOrder.SweepWork
open Product Selection Auxiliary Auxiliary.Compressed

variable {I K : Type} [Fintype I] [DecidableEq I] [Field K] [DecidableEq K]
  {n : I → ℕ} {C D : Finset I} {k : ℕ} {A : Subalgebra K (Matrix (Fin k) (Fin k) K)}
  {w : List I} (R : Train K n w 1) (P : Pivot R.eval C D k)
  {H F : Finset (Finset I)} {B : Finset I} {W M : ℕ}

theorem auxiliary (hf : UniformFamily P.V H F A) (hb : B ∈ F)
    (t : Three K A) (hn : w.Nodup) (ha : w.toFinset = Finset.univ)
    (hw : R.Bounded W) (hd : ∀ i ∈ w, n i ≤ M) :
    let out := play (build R P B t) (query B)
    out.1.map decode = Auxiliary.run hf B t ∧
    out.2 ≤ (B.card^4+1) * capOps (w.length+2) (max 3 (M+1)) (max 3 (k*k*W)) 5 := by
  have h := play_cost (build R P B t) (Batch.ordered hn) (Batch.full ha)
    (fun i hi => (width R P B t hw i hi).2) (Batch.dims hd) (query B)
  rw [Compressed.eval R P hf hb t hn ha,Batch.length] at h
  refine ⟨?_,h.trans (Nat.mul_le_mul_right _ (solve_three hf B t).2.2)⟩
  simp only [play_eq _ (Batch.ordered hn) (Batch.full ha),
    Compressed.eval R P hf hb t hn ha,Auxiliary.run,search]

end TTOrder.SweepWork
