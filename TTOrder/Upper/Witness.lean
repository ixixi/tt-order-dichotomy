module

public import TTOrder.Upper.Project

/-! The combinatorics of local rank detection. The local detection hypothesis
is explicit. In particular it is not inferred from finite-field sampling. -/

@[expose] public section
namespace TTOrder

variable {I : Type} [DecidableEq I]
abbrev Test (I : Type) := Finset I → Finset I → ℕ

/-- Each partial test gives a lower bound at every separating cut. -/
def SoundTests (r : Finset I → ℕ) (h : Test I) : Prop :=
  ∀ {L R S}, L ⊆ S → Disjoint S R → h L R ≤ r S

/-- One-step input from the local detection lemma. -/
def LocalGain (r : Finset I → ℕ) (h : Test I) : Prop :=
  ∀ {L R S}, L ⊆ S → Disjoint S R → h L R < r S →
    (∃ i ∈ S, i ∉ L ∧ h L R < h (insert i L) R) ∨
    (∃ j ∉ S, j ∉ R ∧ h L R < h L (insert j R)) ∨
    (∃ i ∈ S, i ∉ L ∧ ∃ j ∉ S, j ∉ R ∧ h L R < h (insert i L) (insert j R))

variable {r : Finset I → ℕ} {h : Test I} {L R S : Finset I}

theorem small_witness (sound : SoundTests r h) (gain : LocalGain r h)
    (hl : L ⊆ S) (hr : Disjoint S R) :
    ∃ A B, L ⊆ A ∧ R ⊆ B ∧ A ⊆ S ∧ Disjoint S B ∧ h A B = r S ∧
      A.card ≤ L.card + (r S - h L R) ∧ B.card ≤ R.card + (r S - h L R) := by
  suffices aux : ∀ k : ℕ, ∀ {L R}, L ⊆ S → Disjoint S R → r S ≤ h L R + k →
      ∃ A B, L ⊆ A ∧ R ⊆ B ∧ A ⊆ S ∧ Disjoint S B ∧ h A B = r S ∧
        A.card ≤ L.card + k ∧ B.card ≤ R.card + k by
    exact aux _ hl hr (by omega)
  intro k
  induction k with
  | zero =>
    intro L R hl hr hk
    exact ⟨L,R,Finset.Subset.refl _,Finset.Subset.refl _,hl,hr,
      le_antisymm (sound hl hr) (by omega), le_rfl, le_rfl⟩
  | succ k ih =>
    intro L R hl hr hk
    by_cases he : h L R = r S
    · exact ⟨L,R,Finset.Subset.refl _,Finset.Subset.refl _,hl,hr,he,by omega,by omega⟩
    have hlt := lt_of_le_of_ne (sound hl hr) he
    obtain ⟨A,B,hla,hrb,ha,hb,hg,hca,hcb⟩ :
        ∃ A B, L ⊆ A ∧ R ⊆ B ∧ A ⊆ S ∧ Disjoint S B ∧ h L R < h A B ∧
          A.card ≤ L.card + 1 ∧ B.card ≤ R.card + 1 := by
      rcases gain hl hr hlt with ⟨i,hi,_,g⟩ | ⟨j,hj,_,g⟩ | ⟨i,hi,_,j,hj,_,g⟩
      · exact ⟨insert i L,R,Finset.subset_insert _ _,Finset.Subset.refl _,
          Finset.insert_subset hi hl,hr,g,Finset.card_insert_le ..,by omega⟩
      · exact ⟨L,insert j R,Finset.Subset.refl _,Finset.subset_insert _ _,
          hl,Finset.disjoint_insert_right.mpr ⟨hj,hr⟩,g,by omega,Finset.card_insert_le ..⟩
      · exact ⟨insert i L,insert j R,Finset.subset_insert _ _,Finset.subset_insert _ _,
          Finset.insert_subset hi hl,Finset.disjoint_insert_right.mpr ⟨hj,hr⟩,g,
          Finset.card_insert_le ..,Finset.card_insert_le ..⟩
    obtain ⟨C,D,hac,hbd,hc,hd,g,hcc,hcd⟩ := ih ha hb (by omega)
    exact ⟨C,D,hla.trans hac,hrb.trans hbd,hc,hd,g,by omega,by omega⟩

/-- An edge is tested even when a unary test has already forced one endpoint. -/
def Arrow (h : Test I) (L R : Finset I) (i j : I) : Prop :=
  i ∉ L ∧ i ∉ R ∧ j ∉ L ∧ j ∉ R ∧ i ≠ j ∧ h L R < h (insert i L) (insert j R)

def MustLeft (h : Test I) (L R : Finset I) (j : I) : Prop :=
  j ∈ L ∨ (j ∉ L ∧ j ∉ R ∧ h L R < h L (insert j R))

def MustRight (h : Test I) (L R : Finset I) (i : I) : Prop :=
  i ∈ R ∨ (i ∉ L ∧ i ∉ R ∧ h L R < h (insert i L) R)

structure Follows (h : Test I) (L R S : Finset I) : Prop where
  left : ∀ i, MustLeft h L R i → i ∈ S
  right : ∀ i, MustRight h L R i → i ∉ S
  closed : ∀ i j, Arrow h L R i j → i ∈ S → j ∈ S

theorem follows_iff (sound : SoundTests r h) (gain : LocalGain r h) :
    Follows h L R S ↔ L ⊆ S ∧ Disjoint S R ∧ r S = h L R := by
  constructor
  · intro hs
    have hl : L ⊆ S := fun i hi => hs.left i (.inl hi)
    have hr : Disjoint S R := Finset.disjoint_left.mpr fun i hi hj => hs.right i (.inl hj) hi
    refine ⟨hl,hr,(sound hl hr).eq_or_lt.resolve_right ?_ |>.symm⟩
    intro hlt
    rcases gain hl hr hlt with ⟨i,hi,hil,g⟩ | ⟨j,hj,hjr,g⟩ | ⟨i,hi,hil,j,hj,hjr,g⟩
    · exact hs.right i (.inr ⟨hil,Finset.disjoint_left.mp hr hi,g⟩) hi
    · exact hj (hs.left j (.inr ⟨mt (@hl j) hj,hjr,g⟩))
    · exact hj (hs.closed i j ⟨hil,Finset.disjoint_left.mp hr hi,mt (@hl j) hj,hjr,
        fun e => hj (e ▸ hi),g⟩ hi)
  · rintro ⟨hl,hr,he⟩
    constructor
    · rintro j (hj|⟨_,_,g⟩)
      · exact hl hj
      by_contra hn
      exact g.not_ge ((sound hl (Finset.disjoint_insert_right.mpr ⟨hn,hr⟩)).trans_eq he)
    · rintro i (hi|⟨_,_,g⟩) hx
      · exact Finset.disjoint_left.mp hr hx hi
      exact g.not_ge ((sound (Finset.insert_subset hx hl) hr).trans_eq he)
    · rintro i j ⟨_,_,_,_,_,g⟩ hi
      by_contra hn
      exact g.not_ge ((sound (Finset.insert_subset hi hl)
        (Finset.disjoint_insert_right.mpr ⟨hn,hr⟩)).trans_eq he)


abbrev Requires (h : Test I) (L R : Finset I) :=
  Relation.ReflTransGen (Arrow h L R)

def Forced (h : Test I) (L R : Finset I) (i : I) : Prop :=
  ∃ j, MustLeft h L R j ∧ Requires h L R j i

def Block (h : Test I) (L R : Finset I) (i j : I) : Prop :=
  Requires h L R i j ∧ Requires h L R j i

def MaximalBlock (h : Test I) (L R S : Finset I) (i : I) : Prop :=
  i ∈ S ∧ ¬ Forced h L R i ∧ ∀ j ∈ S, Requires h L R j i → Requires h L R i j

theorem Follows.requires_mem (hs : Follows h L R S) {i j : I} (hi : i ∈ S)
    (hij : Requires h L R i j) : j ∈ S := by
  induction hij with
  | refl => exact hi
  | tail _ he ih => exact hs.closed _ _ he ih

theorem Follows.forced_mem (hs : Follows h L R S) {i : I} (hi : Forced h L R i) :
    i ∈ S := by
  obtain ⟨j,hj,hji⟩ := hi
  exact hs.requires_mem (hs.left _ hj) hji

/-- The maximal selected components determine the cut once left forces are propagated. -/
theorem maximal_cover (hs : Follows h L R S) (i : I) :
    i ∈ S ↔ Forced h L R i ∨ ∃ j, MaximalBlock h L R S j ∧ Requires h L R j i := by
  classical
  refine ⟨fun hi => ?_, ?_⟩
  · by_cases hf : Forced h L R i
    · exact .inl hf
    let pred (j : I) := S.filter fun k => Requires h L R k j
    have hp (j k : I) : k ∈ pred j ↔ k ∈ S ∧ Requires h L R k j := Finset.mem_filter
    obtain ⟨j,hj,hmin⟩ := Finset.exists_min_image (pred i) (fun k => (pred k).card)
      ⟨i,(hp i i).mpr ⟨hi,.refl⟩⟩
    obtain ⟨hjs,hji⟩ := (hp i j).mp hj
    refine .inr ⟨j,⟨hjs, ?_, ?_⟩,hji⟩
    · rintro ⟨a,ha,haj⟩
      exact hf ⟨a,ha,haj.trans hji⟩
    · intro k hk hkj
      have hsub : pred k ⊆ pred j := by
        intro a ha
        obtain ⟨ha',hak⟩ := (hp k a).mp ha
        exact (hp j a).mpr ⟨ha',hak.trans hkj⟩
      have he := Finset.eq_of_subset_of_card_le hsub (hmin k ((hp i k).mpr ⟨hk,hkj.trans hji⟩))
      exact ((hp k j).mp (he.symm ▸ (hp j j).mpr ⟨hjs,.refl⟩)).2
  · rintro (hf | ⟨j,hm,hji⟩)
    · exact hs.forced_mem hf
    · exact hs.requires_mem hm.1 hji

/-- Delete whole components simultaneously, allowing any set of representatives. -/
noncomputable def eraseBlocks (h : Test I) (L R S : Finset I) (D : Set I) : Finset I := by
  classical
  exact S.filter fun i => ¬ ∃ j ∈ D, Block h L R i j

theorem Follows.erase (hs : Follows h L R S) (D : Set I) (hD : ∀ j ∈ D, MaximalBlock h L R S j) :
    Follows h L R (eraseBlocks h L R S D) := by
  classical
  have he (i : I) : i ∈ eraseBlocks h L R S D ↔ i ∈ S ∧ ¬ ∃ j ∈ D, Block h L R i j :=
    Finset.mem_filter
  constructor
  · intro i hi
    refine (he i).mpr ⟨hs.left i hi, ?_⟩
    rintro ⟨j,hj,hij⟩
    exact (hD j hj).2.1 ⟨i,hi,hij.1⟩
  · exact fun i hi hm => hs.right i hi ((he i).mp hm).1
  · intro i j e hi
    obtain ⟨hi',hne⟩ := (he i).mp hi
    refine (he j).mpr ⟨hs.closed i j e hi', ?_⟩
    rintro ⟨k,hk,hjk⟩
    have hik := (Relation.ReflTransGen.single e).trans hjk.1
    exact hne ⟨k,hk,hik,(hD k hk).2.2 i hi' hik⟩

theorem implication_cube (sound : SoundTests r h) (gain : LocalGain r h)
    (hl : L ⊆ S) (hr : Disjoint S R) (he : r S = h L R) (D : Set I)
    (hD : ∀ j ∈ D, MaximalBlock h L R S j) :
    L ⊆ eraseBlocks h L R S D ∧ Disjoint (eraseBlocks h L R S D) R ∧
      r (eraseBlocks h L R S D) = r S := by
  have hs := (follows_iff sound gain).mpr ⟨hl,hr,he⟩
  rw [he]
  exact (follows_iff sound gain).mp (hs.erase D hD)

variable {K : Type} [Field K] [Fintype I] {n : I → ℕ}

/-- Totalize the evaluation test by returning zero on overlapping groups. -/
noncomputable def partialRank (T : Tensor K n) : Test I :=
  fun L R => if hd : Disjoint L R then evaluationRank T L R hd else 0

theorem partialRank_sound (T : Tensor K n) : SoundTests (cutRank T) (partialRank T) := by
  intro L R S hl hr
  obtain ⟨z,hz⟩ := evaluationRank_attained T (hr.mono_left hl)
  rw [partialRank, dite_eq_left (hr.mono_left hl), ← hz]
  exact contracted_rank_le T _ _ hl hr

end TTOrder
