module

public import TTOrder.Algebra.Open.Count
public import TTOrder.Algebra.Product.Cube
public import TTOrder.TT

/-! Bound simultaneous openings directly from a rank witness. -/

@[expose] public section
namespace TTOrder

open Product

variable {I K : Type} [Fintype I] [DecidableEq I] [Field K] [Infinite K]
  {n : I → ℕ} {T : Tensor K n} {L R S Y : Finset I}

theorem open_bound (hn : T ≠ 0) (hw : Witness T L R S) (Y : Finset I) :
    (openBlocks (family T L R S) Y).card + 2 ≤ cutRank T Y + cutRank T S := by
  obtain ⟨p⟩ := hw.pivot
  exact open_count p (cutRank_pos hn S) hw.bottom.2.2.le (cutRank_compl T S).le
    (fun _ hb => hw.tight hb) (fun _ hb _ he => blocks_disjoint hb he) Y
    (fun _ hb => hw.strict hb)

theorem open_le_six (hn : T ≠ 0) (hw : Witness T L R S) (hy : cutRank T Y ≤ 4) :
    (openBlocks (family T L R S) Y).card ≤ 6 := by
  have h := open_bound hn hw Y
  have hs := hw.good
  omega

end TTOrder
