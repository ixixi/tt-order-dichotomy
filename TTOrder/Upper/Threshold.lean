module

public import TTOrder.Upper.Witness

/-! Width four only uses tests through size five. This interface never
requires a bounded evaluation field to realize arbitrary generic ranks. -/

@[expose] public section
namespace TTOrder

variable {I : Type} [DecidableEq I] {r : Finset I → ℕ} {h : Test I}
  {L R S : Finset I} {b : ℕ}

def capTest (h : Test I) (b : ℕ) : Test I := fun L R => min (h L R) (b+1)
def capRank (r : Finset I → ℕ) (b : ℕ) := fun S => min (r S) (b+1)

omit [DecidableEq I] in
theorem SoundTests.cap (hs : SoundTests r h) (b : ℕ) :
    SoundTests (capRank r b) (capTest h b) :=
  fun hl hr => min_le_min_right _ (hs hl hr)

theorem LocalGain.cap (hg : LocalGain r h) (b : ℕ) :
    LocalGain (capRank r b) (capTest h b) := by
  intro L R S hl hr hlt
  unfold capRank capTest at hlt
  have keep (k : ℕ) (hk : h L R < k) : min (h L R) (b+1) < min k (b+1) := by omega
  rcases hg hl hr (by omega) with ⟨i,hi,hil,g⟩ | ⟨j,hj,hjr,g⟩ | ⟨i,hi,hil,j,hj,hjr,g⟩
  · exact .inl ⟨i,hi,hil,keep _ g⟩
  · exact .inr (.inl ⟨j,hj,hjr,keep _ g⟩)
  · exact .inr (.inr ⟨i,hi,hil,j,hj,hjr,keep _ g⟩)

omit [DecidableEq I] in
theorem capped_equality (hk : h L R ≤ b) :
    capRank r b S = capTest h b L R ↔ r S = h L R := by
  unfold capRank capTest
  omega

theorem small_witness_four (hs : SoundTests r h)
    (hg : LocalGain (capRank r 4) (capTest h 4))
    (hl : L ⊆ S) (hr : Disjoint S R) (hpos : 1 ≤ h L R) (hgood : r S ≤ 4) :
    ∃ A B, L ⊆ A ∧ R ⊆ B ∧ A ⊆ S ∧ Disjoint S B ∧ h A B = r S ∧
      A.card ≤ L.card + 3 ∧ B.card ≤ R.card + 3 := by
  obtain ⟨A,B,h1,h2,ha,hb,he,hca,hcb⟩ := small_witness (hs.cap 4) hg hl hr
  have hk := (hs ha hb).trans hgood
  refine ⟨A,B,h1,h2,ha,hb,((capped_equality hk).mp he.symm).symm,?_⟩
  unfold capRank capTest at hca hcb
  constructor <;> omega

theorem implication_cube_four (hs : SoundTests r h)
    (hg : LocalGain (capRank r 4) (capTest h 4)) (hl : L ⊆ S) (hr : Disjoint S R)
    (he : r S = h L R) (hgood : r S ≤ 4) (D : Set I)
    (hD : ∀ j ∈ D, MaximalBlock (capTest h 4) L R S j) :
    L ⊆ eraseBlocks (capTest h 4) L R S D ∧
      Disjoint (eraseBlocks (capTest h 4) L R S D) R ∧
      r (eraseBlocks (capTest h 4) L R S D) = r S := by
  have hk := (hs hl hr).trans hgood
  have he' := (capped_equality hk).mpr he
  obtain ⟨h1,h2,h3⟩ := implication_cube (hs.cap 4) hg hl hr he' D hD
  exact ⟨h1,h2,((capped_equality hk).mp (h3.trans he')).trans he.symm⟩

end TTOrder
