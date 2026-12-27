module

public import TTOrder.Cost.Height.Layer
public import TTOrder.Cost.Oracle.Work

/-! The rational threshold oracle can use the grid of integers 0,...,j.
A repeated slot in a sparse probe adds its weight again. We keep the
same denominator for every candidate, including the discarded rows. -/

@[expose] public section
namespace TTOrder.Height

open Encoding Oracle Finset

variable {I : Type} {n : I → ℕ} {w : List I} {p q m j : ℕ}

/-- A cardinality j+1 grid, valid for the degree-j specialization. -/
def grid (j : ℕ) : Finset ℚ := (range (j+1)).image Nat.cast

theorem grid_card (j : ℕ) : (grid j).card = j+1 := by
  rw [grid,card_image_of_injective _ Nat.cast_injective,card_range]

theorem on_grid {u : ℚ} (h : u ∈ grid j) : Cleared 1 j u := by
  obtain ⟨a,h₀,rfl⟩ := mem_image.mp h
  have ha : a ≤ 2^j := (Nat.le_of_lt_succ (mem_range.mp h₀)).trans Nat.lt_two_pow_self.le
  exact ⟨a,by simp,by simpa⟩

theorem sparse_probe (z : Labels (grid j) j m) (a : Fin m) :
    Cleared 1 (j+j) (sparseRead z a) := by
  unfold sparseRead
  apply Cleared.sum
  · intro t
    cases z t with
    | none => exact Cleared.zero _ _
    | some v =>
      dsimp only
      split
      · exact on_grid v.2.property
      exact Cleared.zero _ _
  rw [Fintype.card_fin]
  exact Nat.lt_two_pow_self.le

variable [DecidableEq I] {L R : Finset I}

theorem menu_entry {i : I} {u : SlotTable ℚ j (n i)}
    (hu : u ∈ menu n j L R (grid j) i) (a b : Fin j) (x : Fin (n i)) :
    Cleared 1 (j+j) (u a b x) := by
  classical
  simp only [menu] at hu
  split at hu
  · simp only [mem_image] at hu
    obtain ⟨v,_,rfl⟩ := hu
    dsimp only
    split
    · exact Cleared.one _
    exact Cleared.zero _ _
  split at hu
  · simp only [mem_image] at hu
    obtain ⟨v,_,rfl⟩ := hu
    dsimp only
    split
    · exact Cleared.one _
    exact Cleared.zero _ _
  simp only [mem_image] at hu
  obtain ⟨v,_,rfl⟩ := hu
  exact sparse_probe v x

def rowBits (j N d : ℕ) := (2*N + (j+j)*d)*j

theorem bundle_entry (C : Train ℚ n w p) (u : Plan ℚ n j)
    (hu : ∀ i ∈ w, u i ∈ menu n j L R (grid j) i) (a : LiftIndex j p) :
    Cleared (denom (coefficients C)^j)
      (rowBits j (payload (coefficients C)) w.length) (bundle C u a) := by
  have hi (b : Fin j) :=
    weighted C (fun i => u i (a.1 b) b)
      (fun i h => menu_entry (hu i h) (a.1 b) b) (a.2 b)
  simpa only [Fintype.card_fin,rowBits,bundle] using Cleared.prod hi

/-- The whole set examined before selecting a basis, with the boundary
state alone retained at the empty suffix. -/
noncomputable def candidates (A : Menu ℚ n j) :
    {w : List I} → {p : ℕ} → Train ℚ n w p → Finset (Row ℚ n j p)
  | _,_,.nil => {(1,0)}
  | _,_,.cons G C => expand A G (sweep A C)

theorem kept (A : Menu ℚ n j) (C : Train ℚ n w p) : sweep A C ⊆ candidates A C := by
  cases C with
  | nil => exact Subset.rfl
  | cons G C => exact reduce_subset _

theorem candidate_sound (A : Menu ℚ n j) (C : Train ℚ n w p) (hn : w.Nodup)
    {x : Row ℚ n j p} (hx : x ∈ candidates A C) :
    x.1 = bundle C x.2 ∧ ∀ i ∈ w, x.2 i ∈ A i := by
  cases C with
  | nil => exact sweep_sound A _ hn x hx
  | @cons i v p t G C =>
    obtain ⟨hi,hv⟩ := List.nodup_cons.mp hn
    obtain ⟨a,ha,y,hy,rfl⟩ := (mem_expand A G _).mp hx
    obtain ⟨he,hf⟩ := sweep_sound A C hv y hy
    have h0 : ∀ k ∈ v, Function.update y.2 i a k = y.2 k :=
      fun k hk => Function.update_of_ne (by rintro rfl; contradiction) _ _
    constructor
    · simp only [he,bundle_cons,Function.update_self,bundle_agree C _ _ h0]
    · intro k hk
      rcases List.mem_cons.mp hk with rfl|hk
      · simpa using ha
      · simp only [h0 k hk]
        exact hf _ hk

theorem candidate_entry (C : Train ℚ n w p) (hn : w.Nodup) {x : Row ℚ n j p}
    (hx : x ∈ candidates (menu n j L R (grid j)) C) (a : LiftIndex j p) :
    Cleared (denom (coefficients C)^j)
      (rowBits j (payload (coefficients C)) w.length) (x.1 a) := by
  obtain ⟨he,hf⟩ := candidate_sound _ C hn hx
  rw [he]
  exact bundle_entry C _ hf a

/-- Every square submatrix of the candidate rows. -/
theorem candidate_det {r : ℕ} (C : Train ℚ n w p) (hn : w.Nodup)
    (x : Fin r → Row ℚ n j p) (hx : ∀ i, x i ∈ candidates (menu n j L R (grid j)) C)
    (a : Fin r → LiftIndex j p) :
    Cleared ((denom (coefficients C)^j)^r)
      (r*r + rowBits j (payload (coefficients C)) w.length * r)
      (Matrix.of fun i k => (x i).1 (a k)).det :=
  Cleared.det fun i k => candidate_entry C hn (hx i) (a k)

theorem readout_size (C : Train ℚ n w 1) (hn : w.Nodup) {x : Row ℚ n j 1}
    (hx : x ∈ sweep (menu n j L R (grid j)) C) :
    Cleared (denom (coefficients C)^j)
      (j*j + rowBits j (payload (coefficients C)) w.length) (readout ℚ j x.1) := by
  apply Cleared.sum
  · intro σ
    have h := (Cleared.sign (Equiv.Perm.sign σ)).mul
      (candidate_entry C hn (kept _ _ hx) (σ,fun _ => 0))
    simpa only [one_mul,zero_add] using h
  rw [Fintype.card_perm,Fintype.card_fin,pow_mul]
  exact (Nat.factorial_le_pow _).trans (Nat.pow_le_pow_left Nat.lt_two_pow_self.le _)

end TTOrder.Height
