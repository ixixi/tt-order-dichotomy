module

public import TTOrder.Cost.Oracle.Menu

/-! Exact threshold detection with a witness from the compressed input.
The labels in a surviving row directly specify each physical coordinate
or the shared outside vector at its layer. -/

@[expose] public section
namespace TTOrder.Oracle

open Finset
variable {K I : Type} [Field K] [DecidableEq I] {n : I → ℕ} {j : ℕ}
  {L R : Finset I} {S : Finset K} {w : List I}

def table (r : Fin j → Cells n L) (c : Fin j → Cells n R) (z : Covectors K n) :
    Plan K n j := fun i a b => weight L (r a) (weight R (c b) z) i

open scoped Classical in
theorem table_mem (r : Fin j → Cells n L) (c : Fin j → Cells n R)
    (z : Covectors K n) (hz : ∀ i, (univ.filter fun v => z i v ≠ 0).card ≤ j ∧
      ∀ v, z i v ≠ 0 → z i v ∈ S) (i : I) : table r c z i ∈ menu n j L R S i := by
  classical
  by_cases hl : i ∈ L
  · simp only [menu,ite_eq_left hl]
    exact mem_image.mpr ⟨fun a => r a ⟨i,hl⟩,mem_univ _, by
      funext a b v; simp [table,weight,hl]⟩
  by_cases hr : i ∈ R
  · simp only [menu,ite_eq_right hl,ite_eq_left hr]
    exact mem_image.mpr ⟨fun b => c b ⟨i,hr⟩,mem_univ _, by
      funext a b v; simp [table,weight,hl,hr]⟩
  obtain ⟨x,hx⟩ := sparseRead_onto (z i) (hz i).1 (hz i).2
  simp only [menu,ite_eq_right hl,ite_eq_right hr]
  exact mem_image.mpr ⟨x,mem_univ _,by funext a b v; simp [table,weight,hx,hl,hr]⟩

open scoped Classical in
def Thin (j : ℕ) (z : Covectors K n) : Prop :=
  ∀ i, (univ.filter fun v => z i v ≠ 0).card ≤ j

theorem table_of_mem (hd : Disjoint L R) (u : Plan K n j)
    (hu : ∀ i, u i ∈ menu n j L R S i) :
    ∃ (r : Fin j → Cells n L) (c : Fin j → Cells n R) (z : Covectors K n), Thin j z ∧ u = table r c z := by
  classical
  have left (i : ↥L) : ∃ f : Fin j → Fin (n i), ∀ a b v,
      u i a b v = if v = f a then 1 else 0 := by
    have hi := hu i
    simp only [menu,ite_eq_left i.property] at hi
    obtain ⟨f,_,e⟩ := mem_image.mp hi
    exact ⟨f,by rw [← e]; intros; rfl⟩
  have right (i : ↥R) : ∃ f : Fin j → Fin (n i), ∀ a b v,
      u i a b v = if v = f b then 1 else 0 := by
    have hi := hu i
    simp only [menu,ite_eq_right (disjoint_right.mp hd i.property),ite_eq_left i.property] at hi
    obtain ⟨f,_,e⟩ := mem_image.mp hi
    exact ⟨f,by rw [← e]; intros; rfl⟩
  have outside (i : I) : ∃ z : Fin (n i) → K,
      (univ.filter fun v => z v ≠ 0).card ≤ j ∧ (i ∉ L → i ∉ R → ∀ a b, u i a b = z) := by
    by_cases hl : i ∈ L
    · exact ⟨0,by simp,fun h => (h hl).elim⟩
    by_cases hr : i ∈ R
    · exact ⟨0,by simp,fun _ h => (h hr).elim⟩
    have hi := hu i
    simp only [menu,ite_eq_right hl,ite_eq_right hr] at hi
    obtain ⟨f,_,e⟩ := mem_image.mp hi
    exact ⟨sparseRead f,sparseRead_support_le f,by rw [← e]; intros; rfl⟩
  choose f hf using left
  choose g hg using right
  choose z hz using outside
  refine ⟨fun a i => f i a,fun b i => g i b,z,fun i => (hz i).1,?_⟩
  funext i a b v
  by_cases hl : i ∈ L
  · simpa [table,weight,hl] using hf ⟨i,hl⟩ a b v
  by_cases hr : i ∈ R
  · simpa [table,weight,hl,hr] using hg ⟨i,hr⟩ a b v
  · simp [table,weight,hl,hr,(hz i).2 hl hr]

variable [Fintype I]

theorem table_det (C : Train K n w 1) (hn : w.Nodup) (hall : w.toFinset = univ)
    (hd : Disjoint L R) (r : Fin j → Cells n L) (c : Fin j → Cells n R) (z : Covectors K n) :
    readout K j (bundle C (table r c z)) =
      ((contracted C.eval L R hd z).submatrix r c).det := by
  rw [bundle_det C hn hall]
  rfl

theorem row_witness (C : Train K n w 1) (hn : w.Nodup) (hall : w.toFinset = univ)
    (hd : Disjoint L R) {x : Row K n j 1} (hx : x ∈ sweep (menu n j L R S) C) :
    ∃ (r : Fin j → Cells n L) (c : Fin j → Cells n R) (z : Covectors K n),
      Thin j z ∧ x.2 = table r c z ∧ readout K j x.1 =
        ((contracted C.eval L R hd z).submatrix r c).det := by
  obtain ⟨he,hm⟩ := sweep_sound _ C hn x hx
  obtain ⟨r,c,z,hz,h⟩ := table_of_mem (S := S) hd x.2 (fun i => hm i
    (List.mem_toFinset.mp (by rw [hall]; exact mem_univ _)))
  exact ⟨r,c,z,hz,h,by rw [he,h,table_det C hn hall hd]⟩

theorem sweep_threshold (C : Train K n w 1) (hn : w.Nodup) (hall : w.toFinset = univ)
    (hd : Disjoint L R) (hs : j < S.card) :
    j ≤ partialRank C.eval L R ↔
      ∃ x ∈ sweep (menu n j L R S) C, readout K j x.1 ≠ 0 := by
  classical
  constructor
  · intro h
    obtain ⟨z,hz,r,c,he⟩ := (sparse_grid_threshold C.eval hd hs).mp h
    exact (sweep_nonzero _ C hn).mpr ⟨table r c z,fun i _ => table_mem r c z hz i,
      by rw [table_det C hn hall hd]; exact he⟩
  · rintro ⟨x,hx,hnz⟩
    obtain ⟨r,c,z,_,_,he⟩ := row_witness C hn hall hd hx
    rw [he] at hnz
    exact ((minor_iff _).mpr ⟨r,c,hnz⟩).trans (rank_le_partialRank C.eval hd z)

end TTOrder.Oracle
