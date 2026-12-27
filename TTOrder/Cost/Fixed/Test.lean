module

public import TTOrder.Cost.Fixed.Walk

/-! A fixed finite-state test for a cut of a deterministic train.
The final Boolean table depends on the field, the minor size and the
state bound. No field elements have to be kept on the tape. -/

@[expose] public section
namespace TTOrder.Fixed

variable {D W k : ℕ} [NeZero W]

def boardMatrix (K : Type) [Field K] (q : Board k W) : Matrix (Fin k) (Fin k) K :=
  Matrix.of fun i j => if q i j = some 0 then 1 else 0

open scoped Classical in
noncomputable def finalCheck (K : Type) [Field K] (k : ℕ) (U : States k W) : Bool :=
  decide (∃ q ∈ U, (boardMatrix K q).det ≠ 0)

noncomputable def test (K : Type) [Field K] (k : ℕ) (u : List (Letter D W × Bool)) : Bool :=
  finalCheck K k (u.foldl step (initial k W))

theorem finalCheck_iff (K : Type) [Field K] (U : States k W) :
    finalCheck K k U = true ↔ ∃ q ∈ U, (boardMatrix K q).det ≠ 0 := by
  classical
  rw [finalCheck,decide_eq_true_eq]

theorem test_tape (K : Type) [Field K] (k : ℕ) {I : Type} [Fintype I] [DecidableEq I]
    (u : Tape I D W) (hn : (axes u).Nodup) (hall : ∀ i, i ∈ axes u) (S : Finset I) :
    test K k (flags S u) = true ↔ k ≤ cutRank (tensor K u) S := by
  rw [test,finalCheck_iff,cutRank_iff]
  constructor
  · rintro ⟨q,hq,hd⟩
    obtain ⟨z,hz⟩ := (states_iff u hn hall S q).mp hq
    have he : boardMatrix K q = values (tensor K u) S z := by
      ext i j
      simp only [boardMatrix,Matrix.of_apply,values,tensor,hz]
    exact ⟨z,he ▸ hd⟩
  rintro ⟨z,hd⟩
  let q : Board k W := fun a b => run u (pick S z a b) (some 0)
  exact ⟨q,(states_iff u hn hall S q).mpr ⟨z,fun _ _ => rfl⟩,hd⟩

theorem test_iff (K : Type) [Field K] (k : ℕ) (u : List (Letter D W))
    (S : Finset (Fin u.length)) :
    test K k ((tag u).map fun a => (a.2, decide (a.1 ∈ S))) = true ↔
      k ≤ cutRank (checkTensor K u) S := by
  apply test_tape K k (tag u) _ _ S
  · rw [axes_tag]
    exact List.nodup_finRange _
  · rw [axes_tag]
    exact fun i => List.mem_finRange i

theorem test_false_iff (K : Type) [Field K] (b : ℕ) (u : List (Letter D W))
    (S : Finset (Fin u.length)) :
    test K (b+1) (flags S (tag u)) = false ↔ cutRank (checkTensor K u) S ≤ b := by
  rw [← Bool.not_eq_true,flags,test_iff,← Nat.lt_iff_add_one_le,Nat.not_lt]

theorem fits_test (K : Type) [Field K] (b : ℕ) (u : List (Letter D W))
    (w : List (Fin u.length)) :
    Fits (checkTensor K u) b w ↔ w.Nodup ∧ w.toFinset = Finset.univ ∧
      ∀ t, 0 < t → t < w.length → test K (b+1) (flags (w.take t).toFinset (tag u)) = false := by
  simp only [Fits,test_false_iff]

end TTOrder.Fixed
