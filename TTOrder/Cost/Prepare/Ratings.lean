module

public import TTOrder.Cost.Prepare.Uniform

/-! Compare rows of successes and retain the actual orders in the
same slots. Equal scores are broken by list order. -/

@[expose] public section
namespace TTOrder.Prepare
open Search Finset Product Selection Repair Module

abbrev Observations (I : Type) := Finset I → List (Option (List I))

variable {I K A : Type} [DecidableEq I]

def dominates (x y : List (Option (List I))) :=
  (x.zip y).all fun p => !p.1.isSome || p.2.isSome

def lower (F : Finset (Finset I)) (a : Observations I) (Z : Finset I) :=
  F.filter fun B => dominates (a B) (a Z)

def winner (l : List (Finset I)) (a : Observations I) :=
  (l.argmax (fun Z => (lower l.toFinset a Z).card)).getD ∅

def trim (d : ℕ) (v : Option (List I)) :=
  let w := v.getD []
  if w.length ≤ d then w else []

def splice (d : ℕ) (F : Finset (Finset I)) (a : Observations I) (Z : Finset I)
    (w : List I) :=
  F.biUnion fun B =>
    (((a B).zip (a Z)).toFinset ×ˢ range (w.length + 1)).image fun p =>
      spliceOrder w B p.2 (trim d p.1.1) (trim d p.1.2)

def pick (d : ℕ) (l : List (Finset I)) (a : Observations I) (S : Finset I) :=
  let Z := winner l a
  step (S \ Z) (splice d l.toFinset a Z)

theorem winner_spec (l : List (Finset I)) (a : Observations I) (hl : l ≠ []) :
    winner l a ∈ l.toFinset ∧ ∀ B ∈ l.toFinset,
      (lower l.toFinset a B).card ≤ (lower l.toFinset a (winner l a)).card := by
  have h : winner l a ∈ l.argmax (fun Z => (lower l.toFinset a Z).card) := by
    unfold winner
    cases he : l.argmax (fun Z => (lower l.toFinset a Z).card) with
    | none => exact (hl (List.argmax_eq_none.mp he)).elim
    | some x => rfl
  exact ⟨List.mem_toFinset.mpr (List.argmax_mem h),
    fun B hb => List.le_of_mem_argmax (f := fun Z => (lower l.toFinset a Z).card) (List.mem_toFinset.mp hb) h⟩

omit [DecidableEq I] in
theorem zipped (u : List A) (f g : A → Option (List I)) :
    (u.map f).zip (u.map g) = u.map fun t => (f t,g t) := by
  induction u with
  | nil => rfl
  | cons x l ih => simp [ih]

omit [DecidableEq I] in
theorem dominates_iff (u : List A) (f g : A → Option (List I)) :
    dominates (u.map f) (u.map g) = true ↔ ∀ t ∈ u, (f t).isSome → (g t).isSome := by
  simp only [dominates,zipped,List.all_eq_true,List.mem_map,forall_exists_index,and_imp,forall_apply_eq_imp_iff₂]
  apply forall_congr'
  intro t
  apply forall_congr'
  intro _
  cases (f t).isSome <;> cases (g t).isSome <;> decide

variable [Field K] [Fintype I]
  {n : I → ℕ} {T : Tensor K n} {J L R S : Finset I}
  {F : Finset (Finset I)} {a : Observations I} {l : List (Finset I)}
  {p : Pivot T (outer T L R S) Sᶜ (cutRank T S)}
  {U : Subalgebra K (Matrix (Fin (cutRank T S)) (Fin (cutRank T S)) K)}
  (hf : UniformFamily p.V (family T L R S) F U) (m : Memo I)
  (u : List (Kind K U)) (Y : Finset (Kind K U))

def Matches (a : Observations I) :=
  ∀ B ∈ F, a B = u.map (request hf m B)

theorem lower_eq (he : ∀ t, t ∈ Y ↔ t ∈ u) (ha : Matches hf m u a)
    {Z} (hz : Z ∈ F) :
    lower F a Z = below hf m Y Z := by
  classical
  ext B
  rw [lower,below,mem_filter,mem_filter]
  apply and_congr_right
  intro hb
  rw [ha B hb,ha Z hz,dominates_iff]
  constructor
  · intro h t ht
    obtain ⟨ht,hs⟩ := mem_filter.mp ht
    exact mem_filter.mpr ⟨ht,h t ((he t).mp ht) hs⟩
  · intro h t ht hs
    exact (mem_filter.mp (h (mem_filter.mpr ⟨(he t).mpr ht,hs⟩))).2

theorem splice_eq (he : ∀ t, t ∈ Y ↔ t ∈ u) (ha : Matches hf m u a)
    (hy : Covers hf Y) {Z} (hz : Z ∈ F) :
    splice (Fintype.card I) F a Z = trials hf hy (lists hf m) Z := by
  funext w
  ext v
  simp only [splice,trials,mem_biUnion,mem_image]
  constructor
  · rintro ⟨B,hb,q,hq,rfl⟩
    obtain ⟨hq,hr⟩ := mem_product.mp hq
    rw [List.mem_toFinset,ha B hb,ha Z hz,zipped] at hq
    obtain ⟨t,ht,eq⟩ := List.mem_map.mp hq
    exact ⟨((B,t),q.2),mem_product.mpr ⟨mem_product.mpr ⟨hb,(he t).mpr ht⟩,hr⟩,
      by dsimp only; rw [← eq]; rfl⟩
  · rintro ⟨⟨⟨B,t⟩,r⟩,hq,rfl⟩
    obtain ⟨hx,hr⟩ := mem_product.mp hq
    obtain ⟨hb,ht⟩ := mem_product.mp hx
    refine ⟨B,hb,((request hf m B t,request hf m Z t),r),mem_product.mpr ⟨?_,hr⟩,rfl⟩
    rw [List.mem_toFinset,ha B hb,ha Z hz,zipped]
    exact List.mem_map.mpr ⟨t,(he t).mp ht,rfl⟩

theorem pick_rule (he : ∀ t, t ∈ Y ↔ t ∈ u) (ha : Matches hf m u a)
    (hl : l.toFinset = F) (hy : Full hf Y) (hd : finrank K U ≤ 3)
    (hw : Witness T L R S) (hj : J ⊆ L) (hn : Window.NoSingle T J S)
    (H : Finset I) (k : ℕ) :
    Rule T m J H S k (pick (Fintype.card I) l a S) := by
  have hl' : l ≠ [] := by
    have hF : 0 < F.card := by rw [hf.card]; unfold familySize; split_ifs <;> decide
    intro e
    rw [← hl,e] at hF
    simp at hF
  obtain ⟨hz,hb⟩ := winner_spec l a hl'
  rw [hl] at hz hb
  simp only [pick,hl,splice_eq hf m u Y he ha (full_covers hf hy) hz]
  refine .remove hw hj hn hf hd hy hz ?_
  intro B hB
  rw [← lower_eq hf m u Y he ha hz,← lower_eq hf m u Y he ha hB]
  exact hb B hB

end TTOrder.Prepare
