module

public import TTOrder.Upper.Selection.Orders

/-! Choose a maximal test list before seeing any path. The count
uses the number of block indices, so identical lists retain their full
multiplicity. -/

@[expose] public section
namespace TTOrder.Selection

open Module Product

section Max

variable {X Y : Type} (F : Finset X) (P : X → Y → Prop)

def Includes (a b : X) : Prop := ∀ y, P a y → P b y

open Classical in
noncomputable def dominated (b : X) : Finset X := F.filter (fun a => Includes P a b)

theorem dominated_mem {a b : X} :
    a ∈ dominated F P b ↔ a ∈ F ∧ Includes P a b := by
  classical
  exact Finset.mem_filter

theorem maximal {x y : X} (hy : y ∈ F)
    (hle : (dominated F P y).card ≤ (dominated F P x).card)
    (h : Includes P x y) : Includes P y x := by
  have sub : dominated F P x ⊆ dominated F P y := by
    intro z hz
    obtain ⟨hz,hz'⟩ := (dominated_mem F P).mp hz
    exact (dominated_mem F P).mpr ⟨hz,fun t ht => h _ (hz' t ht)⟩
  have he := Finset.eq_of_subset_of_card_le sub hle
  exact ((dominated_mem F P).mp (he.symm ▸
    (show y ∈ dominated F P y from (dominated_mem F P).mpr ⟨hy,fun _ => id⟩))).2

/-- If there is no cyclic triple of failures of containment, a list of
maximum score dominates at least half the family. -/
theorem half [DecidableEq X]
    (hc : ∀ x y z, Includes P x y ∨ Includes P y z ∨ Includes P z x)
    (x : X)
    (hm : ∀ y ∈ F, (dominated F P y).card ≤ (dominated F P x).card) :
    F.card ≤ 2 * (dominated F P x).card := by
  let E := F \ dominated F P x
  by_cases h : E.Nonempty
  · obtain ⟨y,hy,hle⟩ := E.exists_max_image (fun b => (dominated F P b).card) h
    have hfy := (Finset.mem_sdiff.mp hy).1
    have hny : ¬Includes P y x := fun h => (Finset.mem_sdiff.mp hy).2
      ((dominated_mem F P).mpr ⟨hfy,h⟩)
    have hs : F ⊆ dominated F P x ∪ dominated F P y := by
      intro z hz
      by_cases hd : z ∈ dominated F P x
      · exact Finset.mem_union_left _ hd
      have he : z ∈ E := Finset.mem_sdiff.mpr ⟨hz,hd⟩
      refine Finset.mem_union_right _ ((dominated_mem F P).mpr ⟨hz,?_⟩)
      rcases hc z x y with h | h | h
      · exact False.elim (hd ((dominated_mem F P).mpr ⟨hz,h⟩))
      · exact False.elim (hny (maximal F P hfy (hm y hfy) h))
      exact maximal F P hz (hle z he) h
    have hle' := (Finset.card_le_card hs).trans (Finset.card_union_le ..)
    have := hm y hfy
    omega
  have hs : F ⊆ dominated F P x := fun z hz => by
    by_contra hn
    exact h ⟨z,Finset.mem_sdiff.mpr ⟨hz,hn⟩⟩
  have := Finset.card_le_card hs
  omega

theorem all_of_comparable
    (hc : ∀ x y, Includes P x y ∨ Includes P y x)
    (x : X) (hm : ∀ y ∈ F, (dominated F P y).card ≤ (dominated F P x).card) :
    dominated F P x = F := by
  classical
  refine Finset.filter_eq_self.mpr fun y hy => ?_
  exact (hc y x).elim id (maximal F P hy (hm y hy))

end Max

variable {I K : Type} [Fintype I] [DecidableEq I] [Field K]
  {n : I → ℕ} {T : Tensor K n} {C D : Finset I} {k : ℕ}
  {p : Pivot T C D k} {H F : Finset (Finset I)}
  {A : Subalgebra K (Matrix (Fin k) (Fin k) K)}
  (hf : UniformFamily p.V H F A)

theorem regular_of_viable {B : Finset I} {t : Kind K A} (h : Viable hf B t) :
    Viable hf B .regular := by
  obtain ⟨_,w,hw⟩ := h
  refine ⟨trivial,?_⟩
  cases t with
  | regular => exact ⟨w,hw⟩
  | plus χ => exact ⟨w,plus_regular hf χ hw⟩
  | dual => exact ⟨w.reverse,(reverse_regular hf B _).mp (by simpa using hw)⟩

/-- Noncontainment against a nonempty list in dimension two requires
a character present only in the first list. -/
theorem distinguishing {B E : Finset I} (ha : finrank K A = 2)
    (h : ¬Includes (Viable hf) B E) (he : Viable hf E .regular) :
    ∃ χ, Viable hf B (.plus χ) ∧ ¬Viable hf E (.plus χ) := by
  unfold Includes at h
  push Not at h
  obtain ⟨t,hb,hn⟩ := h
  cases t with
  | regular => contradiction
  | plus χ => exact ⟨χ,hb,hn⟩
  | dual =>
    have eq : finrank K A = 3 := hb.1.1
    omega

private theorem inhabited {B E : Finset I} (h : ¬Includes (Viable hf) B E) :
    Viable hf B .regular := by
  unfold Includes at h
  push Not at h
  obtain ⟨_,hb,_⟩ := h
  exact regular_of_viable hf hb

theorem width_two (ha : finrank K A = 2) (B E G : Finset I) :
    Includes (Viable hf) B E ∨ Includes (Viable hf) E G ∨ Includes (Viable hf) G B := by
  classical
  by_contra! h
  obtain ⟨χ,hχ,hχ'⟩ := distinguishing hf ha h.1 (inhabited hf h.2.1)
  obtain ⟨ψ,hψ,hψ'⟩ := distinguishing hf ha h.2.1 (inhabited hf h.2.2)
  obtain ⟨φ,hφ,hφ'⟩ := distinguishing hf ha h.2.2 (inhabited hf h.1)
  have h₁ : χ ≠ ψ := fun e => hχ' (e.symm ▸ hψ)
  have h₂ : ψ ≠ φ := fun e => hψ' (e.symm ▸ hφ)
  have h₃ : χ ≠ φ := fun e => hφ' (e ▸ hχ)
  let : CommRing A := hf.commRing
  obtain ⟨hfin,hcard⟩ := two_character_bound ha
  let : Fintype (A →ₐ[K] K) := Fintype.ofFinite _
  have hle := Finset.card_le_univ ({χ,ψ,φ} : Finset (A →ₐ[K] K))
  rw [Finset.card_insert_of_notMem (by simp [h₁,h₃]),Finset.card_pair h₂] at hle
  rw [Nat.card_eq_fintype_card] at hcard
  omega

/-- In dimension three every nonempty list contains every legal type. -/
theorem comparable_three (ha : finrank K A = 3) (B E : Finset I) :
    Includes (Viable hf) B E ∨ Includes (Viable hf) E B := by
  by_cases h : Includes (Viable hf) B E
  · exact Or.inl h
  obtain ⟨_,w,hw⟩ := inhabited hf h
  right
  intro t ht
  cases t with
  | regular => exact ⟨trivial,w,hw⟩
  | dual => exact ⟨ht.1,w.reverse,(reverse_regular hf B w).mpr hw⟩
  | plus χ =>
    have eq : finrank K A = 2 := ht.1
    omega

theorem max_score (ha : finrank K A ≤ 3) (star : Finset I)
    (hm : ∀ B ∈ F, (dominated F (Viable hf) B).card ≤ (dominated F (Viable hf) star).card) :
    (if finrank K A = 2 then 8 else 36) ≤ (dominated F (Viable hf) star).card := by
  have hc := hf.card
  have hl := hf.lower
  by_cases h : finrank K A = 2
  · have hn := half F _ (width_two hf h) star hm
    simp [h,familySize] at hc ⊢
    omega
  rw [all_of_comparable F _ (comparable_three hf (by omega)) _ hm,hc]
  simp [show finrank K A = 3 by omega,familySize]

theorem choose_star (ha : finrank K A ≤ 3) :
    ∃ star ∈ F, ∃ G ⊆ F, star ∈ G ∧
      (if finrank K A = 2 then 8 else 36) ≤ G.card ∧
      ∀ B ∈ G, ∀ τ, Viable hf B τ → Viable hf star τ := by
  classical
  have hn : F.Nonempty := Finset.card_pos.mp (by rw [hf.card]; unfold familySize; split_ifs <;> decide)
  obtain ⟨star,hs,hm⟩ := F.exists_max_image (fun B => (dominated F (Viable hf) B).card) hn
  exact ⟨star,hs,dominated F (Viable hf) star,Finset.filter_subset _ _,
    (dominated_mem _ _).mpr ⟨hs,fun _ => id⟩,max_score hf ha star hm,
    fun _ hb => ((dominated_mem _ _).mp hb).2⟩

end TTOrder.Selection
