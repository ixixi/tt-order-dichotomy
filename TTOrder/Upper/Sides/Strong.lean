module

public import TTOrder.Upper.Sides.Boundary

/-! A split of an interior and its exterior has an orientation meeting
the two boundary groups on opposite sides. This gives a sufficient
condition for a side to be strong without counting the exterior groups. -/

@[expose] public section
namespace TTOrder

variable {I K : Type} [Fintype I] [DecidableEq I] [Field K] {n : I → ℕ}
  {T : Tensor K n} {B L R X : Finset I} {k : ℕ}

def CutsBoth (X B : Finset I) : Prop := (B ∩ X).Nonempty ∧ (B ∩ Xᶜ).Nonempty

def StrongSide (T : Tensor K n) (k : ℕ) (B : Finset I) : Prop :=
  B.Nonempty ∧ Bᶜ.Nonempty ∧ cutRank T B = k ∧
  ∀ X : Finset I, cutRank T X ≤ k → CutsBoth X B → ¬ CutsBoth X Bᶜ

theorem RankBoundary.orient (g : RankBoundary T k B L R) (hx : CutsBoth X Bᶜ) :
    ((L ∩ X).Nonempty ∧ (R ∩ Xᶜ).Nonempty) ∨
    ((L ∩ Xᶜ).Nonempty ∧ (R ∩ X).Nonempty) := by
  unfold CutsBoth at hx
  rw [← g.outside,Finset.union_inter_distrib_right,Finset.union_inter_distrib_right,
    Finset.union_nonempty, Finset.union_nonempty] at hx
  have h (P : Finset I) (hp : P.Nonempty) :
      (P ∩ X).Nonempty ∨ (P ∩ Xᶜ).Nonempty := by
    obtain ⟨i,hi⟩ := hp
    by_cases he : i ∈ X
    · exact .inl ⟨i,Finset.mem_inter.mpr ⟨hi,he⟩⟩
    · exact .inr ⟨i,Finset.mem_inter.mpr ⟨hi,Finset.mem_compl.mpr he⟩⟩
  have hL := h L g.left
  have hR := h R g.right
  tauto

theorem strong_side (g : RankBoundary T k B L R) (h : LinkedAt T k)
    (hb : B.Nonempty) (hr : cutRank T B = k)
    (hs : ∀ Q ⊆ B, Q.Nonempty → Q ≠ B → k < cutRank T (L ∪ Q)) :
    StrongSide T k B := by
  have hne : Bᶜ.Nonempty := by rw [← g.outside]; exact g.left.mono Finset.subset_union_left
  refine ⟨hb,hne,hr,?_⟩
  have avoid (X : Finset I) (hm : cutRank T X ≤ k) (hi : CutsBoth X B)
      (hl : (L ∩ X).Nonempty) (hr : (R ∩ Xᶜ).Nonempty) : False := by
    have hne : X ∩ B ≠ B := by
      obtain ⟨i,hmem⟩ := hi.2
      obtain ⟨hb,hn⟩ := Finset.mem_inter.mp hmem
      intro e
      exact Finset.mem_compl.mp hn (Finset.mem_inter.mp (e.symm ▸ hb : i ∈ X ∩ B)).1
    exact (hs _ Finset.inter_subset_right (by rw [Finset.inter_comm]; exact hi.1) hne).not_ge
      ((g.clamp h hl hr).trans hm)
  intro X hm hi ho
  rcases g.orient ho with ⟨hl,hr⟩ | ⟨hl,hr⟩
  · exact avoid X hm hi hl hr
  · exact avoid Xᶜ ((cutRank_compl T X).trans_le hm) ⟨hi.2, by rw [compl_compl]; exact hi.1⟩
      hl (by rwa [compl_compl])

end TTOrder
