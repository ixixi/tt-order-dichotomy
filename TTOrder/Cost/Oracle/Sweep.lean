module

public import TTOrder.Cost.Oracle.Reduce

/-! A sweep from the right boundary, with a label recording the choices
for each surviving row. No step materializes the full tensor. -/

@[expose] public section
namespace TTOrder.Oracle

variable {K I : Type} [Field K] [DecidableEq I] {n : I → ℕ} {j p q : ℕ} {w : List I}

abbrev Plan (K : Type) (n : I → ℕ) (j : ℕ) := ∀ i, SlotTable K j (n i)
abbrev Menu (K : Type) (n : I → ℕ) (j : ℕ) := ∀ i, Finset (SlotTable K j (n i))
abbrev Row (K : Type) (n : I → ℕ) (j p : ℕ) := LiftState K j p × Plan K n j

variable (A : Menu K n j)

noncomputable def expand {i : I} (G : Fin (n i) → Matrix (Fin p) (Fin q) K)
    (B : Finset (Row K n j q)) : Finset (Row K n j p) := by
  classical
  exact ((A i) ×ˢ B).image fun y =>
    (shift G y.1 y.2.1,Function.update y.2.2 i y.1)

theorem mem_expand {i : I} (G : Fin (n i) → Matrix (Fin p) (Fin q) K)
    (B : Finset (Row K n j q)) {x : Row K n j p} :
    x ∈ expand A G B ↔ ∃ a ∈ A i, ∃ y ∈ B,
      (shift G a y.1,Function.update y.2 i a) = x := by
  classical
  simp only [expand,Finset.mem_image,Finset.mem_product,Prod.exists]
  grind

noncomputable def sweep : {w : List I} → {p : ℕ} → Train K n w p → Finset (Row K n j p)
  | _,_,.nil => {(1,0)}
  | _,_,.cons G C => reduce (expand A G (sweep C))

theorem sweep_card (C : Train K n w p) : (sweep A C).card ≤ j.factorial * p ^ j := by
  cases C with
  | nil => simpa [sweep] using (show 1 ≤ j.factorial from Nat.factorial_pos j)
  | cons G C =>
    rw [sweep,← lift_width]
    exact reduce_size _

theorem candidates_card {i : I} (G : Fin (n i) → Matrix (Fin p) (Fin q) K)
    (C : Train K n w q) :
    (expand A G (sweep A C)).card ≤ (A i).card * (j.factorial * q ^ j) := by
  classical
  apply Finset.card_image_le.trans
  rw [Finset.card_product]
  exact Nat.mul_le_mul_left _ (sweep_card A C)

omit [DecidableEq I] in
theorem bundle_agree (C : Train K n w p) (x y : Plan K n j)
    (he : ∀ i ∈ w, x i = y i) : bundle C x = bundle C y := by
  funext s
  apply Finset.prod_congr rfl
  intro b _
  rw [Train.weighted_congr (u := fun i => y i (s.1 b) b) C
    (fun i hi => by rw [he i hi])]

theorem sweep_sound (C : Train K n w p) (hn : w.Nodup) (x : Row K n j p)
    (hx : x ∈ sweep A C) :
    x.1 = bundle C x.2 ∧ ∀ i ∈ w, x.2 i ∈ A i := by
  induction C with
  | nil =>
    rw [sweep,Finset.mem_singleton] at hx
    simp [hx,bundle_nil]
  | @cons i w p q G C ih =>
    obtain ⟨hi,hn⟩ := List.nodup_cons.mp hn
    rw [sweep] at hx
    obtain ⟨a,ha,y,hy,rfl⟩ := (mem_expand A G _).mp (reduce_subset _ hx)
    obtain ⟨he,hf⟩ := ih hn y hy
    have h0 : ∀ k ∈ w, Function.update y.2 i a k = y.2 k :=
      fun k hk => Function.update_of_ne (by rintro rfl; contradiction) _ _
    constructor
    · simp only [he,bundle_cons,Function.update_self,bundle_agree C _ _ h0]
    · intro k hk
      rcases List.mem_cons.mp hk with rfl|hk
      · simpa using ha
      · simp only [h0 k hk]
        exact hf k hk

theorem sweep_vanish (C : Train K n w p) (g : LiftState K j p →ₗ[K] K)
    (hg : ∀ x ∈ sweep A C, g x.1 = 0) (u : Plan K n j) (hu : ∀ i ∈ w, u i ∈ A i) :
    g (bundle C u) = 0 := by
  induction C with
  | nil =>
    rw [bundle_nil]
    exact hg (1,0) (by simp [sweep])
  | @cons i w p q G C ih =>
    rw [sweep] at hg
    rw [bundle_cons]
    refine ih (g.comp (shift G (u i))) ?_ (fun k hk => hu k (List.mem_cons_of_mem i hk))
    intro y hy
    exact reduce_vanish _ g hg (_,Function.update y.2 i (u i))
      ((mem_expand A G _).mpr ⟨u i,hu _ List.mem_cons_self,y,hy,rfl⟩)

theorem sweep_nonzero (C : Train K n w 1) (hn : w.Nodup) :
    (∃ x ∈ sweep A C, readout K j x.1 ≠ 0) ↔
      ∃ u : Plan K n j, (∀ i ∈ w, u i ∈ A i) ∧ readout K j (bundle C u) ≠ 0 := by
  constructor
  · rintro ⟨x,hx,h⟩
    obtain ⟨he,hf⟩ := sweep_sound A C hn x hx
    exact ⟨x.2,hf,he ▸ h⟩
  · rintro ⟨u,hu,h⟩
    by_contra! bad
    exact h (sweep_vanish A C _ bad u hu)

end TTOrder.Oracle
