module

public import TTOrder.Algebra.Open.Budget

/-! Count only partially read blocks. The set of blocks can be any
subfamily of the maximal blocks for which the rank hypotheses hold. -/

@[expose] public section
namespace TTOrder

variable {I : Type} [DecidableEq I]

def openBlocks (family : Finset (Finset I)) (Y : Finset I) :=
  family.filter fun B => (B ∩ Y).Nonempty ∧ ¬ B ⊆ Y

theorem mem_openBlocks {family : Finset (Finset I)} {B Y : Finset I} :
    B ∈ openBlocks family Y ↔ B ∈ family ∧ (B ∩ Y).Nonempty ∧ ¬ B ⊆ Y :=
  Finset.mem_filter

open Product

variable {K : Type} [Field K] [Infinite K] [Fintype I] {n : I → ℕ} {T : Tensor K n}
  {k : ℕ} {C D : Finset I} {family : Finset (Finset I)}

theorem open_count (p : Pivot T C D k) (hk : 0 < k) (hc : cutRank T C ≤ k)
    (hd : cutRank T D ≤ k) (ht : ∀ B ∈ family, Tight T C D k B)
    (hp : ∀ B ∈ family, ∀ E ∈ family, B ≠ E → Disjoint B E)
    (Y : Finset I) (hr : ∀ B ∈ family, (B ∩ Y).Nonempty → ¬ B ⊆ Y →
      k < cutRank T (C ∪ (B ∩ Y))) :
    (openBlocks family Y).card + 2 ≤ cutRank T Y + k := by
  let J := {B // B ∈ openBlocks family Y}
  have h (i : J) := mem_openBlocks.mp i.property
  have e := p.open_budget hk hc hd (fun i : J => i.val) (fun i => ht _ (h i).1)
    (fun i j ne => hp _ (h i).1 _ (h j).1 (fun eq => ne (Subtype.ext eq)))
    (fun i => hr _ (h i).1 (h i).2.1 (h i).2.2)
  simpa only [J,Fintype.card_coe] using e

end TTOrder
