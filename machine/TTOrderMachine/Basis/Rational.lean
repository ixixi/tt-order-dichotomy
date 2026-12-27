module

public import TTOrder.Cost.RawBasis
public import CslibFrontier.Computability.PolyTime.LinearAlgebra.RationalElimination
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List

/-! RowTable and the rank subroutine use the same default zero entry,
even for ragged lists. The unary row count is computed from the list. -/

@[expose] public section
namespace TTOrder.RawBasis

open Cslib.Encoding Cslib.LinearAlgebra Turing.MultiTapeTM ComputableInPolyTime

theorem rational_rank_time :
    ComputableInPolyTime (fun t : List (List ℚ) × ℕ => (matrix t.1 t.2).rank)
      (encProd (encList (encList encRat)) encUnary) encUnary := by
  let rows := encList (encList encRat)
  let table (t : List (List ℚ) × ℕ) : RatTable := ⟨t.1.length,t.2,t.1⟩
  have hr := fst rows encUnary
  have hk := snd rows encUnary
  have hh := (length_list (encList encRat)).comp hr
  have hf : ComputableInPolyTime (fun t => (t.1.length,t.2,t.1))
      (encProd rows encUnary) RatTable.encFields := hh.prod (hk.prod hr)
  have he : ComputableInPolyTime
      (fun t : ℕ × ℕ × List (List ℚ) => (⟨t.1,t.2.1,t.2.2⟩ : RatTable))
      RatTable.encFields RatTable.enc := of_eq fun _ => rfl
  have ht : ComputableInPolyTime table (encProd rows encUnary) RatTable.enc := he.comp hf
  have h : (fun t : List (List ℚ) × ℕ => (matrix t.1 t.2).rank) = ratRank ∘ table :=
    funext fun t => (ratRank_eq (table t)).symm
  rw [h]
  exact ratRank_computableInPolyTime.comp ht

end TTOrder.RawBasis
