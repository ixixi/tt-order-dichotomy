module

public import TTOrder.Upper.Crossing.Array

/-! A crossing bound at any threshold one above the guaranteed rank. -/

@[expose] public section
namespace TTOrder.Crossing

open Matrix Submodule Module

variable {K A B C D : Type} [Field K] [Fintype A] [Fintype B] [Fintype C] [Fintype D]
  {E : Quad K A B C D} {a : A} {c : C} {k : ℕ}

/-- At most one new direction is available beyond the distinguished slice.
Fixing the third index transports the inclusion to the entire front. -/
theorem spread {U W : Submodule K (D → K)}
    (h : (front E).rank ≤ (band E a).rank + 1)
    (hu : ∀ b c, E a b c ∈ U) (hw : U ≤ W)
    {x : A} {b : B} {y : C} (ho : E x b y ∉ U)
    {z : C} (hz : E x b z ∈ W) (p : A) (q : B) : E p q z ∈ W := by
  let f := (front E).row (x,b)
  have hn : f ∉ rows (band E a) := fun hm => ho (band_eval hu hm y)
  have he : rows (band E a) ⊔ K ∙ f = rows (front E) := by
    apply eq_of_le_of_finrank_le
    · exact sup_le (band_sub E a) ((span_singleton_le_iff_mem ..).mpr (subset_span ⟨_,rfl⟩))
    · rw [finrank_sup_span_singleton hn]
      simpa only [rows,finrank_span_range_row] using h
  have hm : (front E).row (p,q) ∈ rows (band E a) ⊔ K ∙ f := by
    rw [he]
    exact subset_span ⟨_,rfl⟩
  obtain ⟨u,hu',v,hv,e⟩ := mem_sup.mp hm
  obtain ⟨r,rfl⟩ := mem_span_singleton.mp hv
  change (fun d => (front E).row (p,q) (z,d)) ∈ W
  rw [← e]
  exact W.add_mem (hw (band_eval hu hu' z)) (W.smul_mem r hz)

/-- When both full supports exceed the common rank, a distinguished
slice can introduce no new D-vector beyond the corner. -/
theorem thin (hk : k ≤ (corner E a c).rank)
    (hp : (front E).rank ≤ k+1) (hq : (front (turn E)).rank ≤ k+1)
    (hb : k < (inside E).rank) (he : k+1 < (outside E).rank) :
    (corner E a c).rank = k ∧ ∀ b z, E a b z ∈ rows (corner E a c) := by
  have hs := corner_le_band E a c
  have ht := corner_le_wing E a c
  have hn : (band E a).rank < (front E).rank := lt_of_not_ge fun h =>
    he.not_ge ((outside_le_wing h).trans ((wing_le_front E a).trans hq))
  have hn' : (wing E a).rank < (front (turn E)).rank := lt_of_not_ge fun h =>
    hb.not_ge ((inside_le_band h).trans (by omega))
  have heq : rows (corner E a c) = rows (wing E a) := by
    apply eq_of_le_of_finrank_le
    · apply span_mono
      rintro _ ⟨b,rfl⟩
      exact ⟨(c,b),rfl⟩
    · simp only [rows,finrank_span_range_row]
      omega
  refine ⟨by omega,fun b z => ?_⟩
  rw [heq]
  exact subset_span ⟨(z,b),rfl⟩

theorem crossing_bound (hk : k ≤ (corner E a c).rank)
    (hp : (front E).rank ≤ k+1) (hq : (front (turn E)).rank ≤ k+1)
    (hb : k < (inside E).rank) : (outside E).rank ≤ k+1 := by
  by_contra! he
  obtain ⟨heq,ha⟩ := thin hk hp hq hb he
  have hk' : k ≤ (corner (turn E) c a).rank := hk
  obtain ⟨_,hc⟩ := thin hk' hq hp (by rwa [inside_turn]) (by rwa [outside_turn])
  let U := rows (corner E a c)
  have hdim : finrank K U = k := (finrank_span_range_row _).trans heq
  obtain ⟨x,b,y,ho⟩ : ∃ x b y, E x b y ∉ U := by
    by_contra! h
    have sub : rows (outside E) ≤ U := by
      apply span_le.mpr
      rintro _ ⟨⟨x,b,y⟩,rfl⟩
      exact h x b y
    have ht := finrank_mono sub
    rw [hdim] at ht
    exact he.not_ge ((finrank_span_range_row _).symm.trans_le (ht.trans (Nat.le_succ k)))
  let W := U ⊔ K ∙ E x b y
  have hW : U ≤ W := le_sup_left
  have h0 : E x b y ∈ W := (le_sup_right : K ∙ E x b y ≤ W) (mem_span_singleton_self _)
  have ht : rows (outside E) ≤ W := by
    apply span_le.mpr
    rintro _ ⟨⟨p,q,z⟩,rfl⟩
    apply spread (hp.trans (Nat.add_le_add_right (hk.trans (corner_le_band E a c)) 1))
      ha hW ho _ p q (z := z)
    exact spread (E := turn E)
      (hq.trans (Nat.add_le_add_right (hk'.trans (corner_le_band (turn E) c a)) 1))
      hc hW (x := y) (b := b) (y := x) ho (z := x) h0 z b
  have hf := finrank_mono ht
  unfold W at hf
  rw [finrank_sup_span_singleton ho,hdim] at hf
  exact he.not_ge ((finrank_span_range_row _).symm.trans_le hf)

theorem crossing_tight (hk : k ≤ (corner E a c).rank)
    (hp : (front E).rank ≤ k) :
    (outside E).rank ≤ (front (turn E)).rank ∧
    ((front (turn E)).rank ≤ (outside E).rank → (inside E).rank ≤ k) := by
  have h := outside_le_wing (hp.trans (hk.trans (corner_le_band E a c)))
  exact ⟨h.trans (wing_le_front E a),fun e =>
    (inside_le_band (e.trans h)).trans ((band_le_front E a).trans hp)⟩

end TTOrder.Crossing
