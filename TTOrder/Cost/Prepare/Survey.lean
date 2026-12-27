module

public import TTOrder.Cost.Prepare.Minimum
public import TTOrder.Upper.Search.Total

/-! One least cut per ordered triple suffices to detect every
crossing of a proposed strong side. For anchors on opposite sides,
the sizes of these cuts also recover the side itself. -/

@[expose] public section
namespace TTOrder.Prepare
open Finset High

variable {I K X A : Type} [DecidableEq I] [Fintype I] [Field K] {n : I → ℕ}
  {T : Tensor K n} {w : List I} {B : Finset I}

section
variable [DecidableEq X] (f : X → Ask I A) (a : A)

def askAll : List X → Ask I (X → A)
  | [] => .done (fun _ => a)
  | i::l => (f i).bind fun v => (askAll l).map fun r => Function.update r i v

omit [DecidableEq I] [Fintype I] in
theorem askAll_eq (r : Answer I) (l : List X) (i : X) (hi : i ∈ l) :
    (askAll f a l).run r i = (f i).run r := by
  induction l with
  | nil => contradiction
  | cons b l ih =>
    rw [askAll,Query.run_bind,Query.run_map]
    by_cases e : i = b
    · subst i; exact Function.update_self ..
    exact (Function.update_of_ne e _ _).trans (ih ((List.mem_cons.mp hi).resolve_left e))

omit [DecidableEq I] [Fintype I] in
theorem askAll_cost (r : Answer I) (l : List X) {c : ℕ}
    (h : ∀ x, (f x).tests r ≤ c) :
    (askAll f a l).tests r ≤ l.length*c := by
  induction l with
  | nil => simp [askAll,Query.tests]
  | cons b l ih =>
    rw [askAll,Query.tests_bind,Query.tests_map,List.length_cons,Nat.succ_mul,Nat.add_comm]
    exact Nat.add_le_add ih (h b)

end

abbrev Survey (I : Type) := I × I × I → Finset I

def triples (w : List I) := w ×ˢ (w ×ˢ w)

def survey (w : List I) : Ask I (Survey I) :=
  askAll (fun p : I × I × I => least w p.1 p.2.1 {p.2.2}) univ (triples w)

def surveyCalls (d : ℕ) := d*(d*d)*(graphCalls d+1)

theorem survey_cost (r : Answer I) :
    (survey w).tests r ≤ surveyCalls w.length := by
  rw [survey]
  exact (askAll_cost _ _ r _ (fun _ => least_cost r |>.le)).trans_eq
    (by simp [triples,List.length_product,surveyCalls])

omit [DecidableEq I] [Fintype I] in
theorem triples_mem (i j u : I) (hi : i ∈ w) (hj : j ∈ w) (hu : u ∈ w) :
    (i,j,u) ∈ triples w := List.mem_product.mpr ⟨hi,List.mem_product.mpr ⟨hj,hu⟩⟩

theorem survey_eq (hw : w.toFinset = univ) (T : Tensor K n) (i j u : I) :
    (survey w).run (oracle T) (i,j,u) = (least w i j {u}).run (oracle T) := by
  have h (a : I) : a ∈ w := List.mem_toFinset.mp (by rw [hw]; exact mem_univ _)
  exact askAll_eq _ _ _ _ _ (triples_mem i j u (h i) (h j) (h u))

def crossing (U B : Finset I) : Bool :=
  decide ((B ∩ U).Nonempty ∧ (B ∩ Uᶜ).Nonempty ∧ (Bᶜ ∩ U).Nonempty ∧ (Bᶜ ∩ Uᶜ).Nonempty)

def clean (w : List I) (c : Survey I) (B : Finset I) :=
  (triples w).all fun p => !crossing (c p) B

theorem clean_iff (w : List I) (c : Survey I) (B : Finset I) :
    clean w c B = true ↔ ∀ p ∈ triples w, CutsBoth (c p) B → ¬ CutsBoth (c p) Bᶜ := by
  simp only [clean,List.all_eq_true,crossing,Bool.not_eq_true',decide_eq_false_iff_not,
    CutsBoth]
  refine forall_congr' fun _ => forall_congr' fun _ => ?_
  tauto

variable [Infinite K]

theorem detects (hw : w.toFinset = univ) (hl : LinkedAt T 2) :
    clean w ((survey w).run (oracle T)) B = true ↔
    ∀ X, cutRank T X ≤ 2 → CutsBoth X B → ¬ CutsBoth X Bᶜ := by
  rw [clean_iff]
  have h (a : I) : a ∈ w := List.mem_toFinset.mp (by rw [hw]; exact mem_univ _)
  constructor
  · rintro hc X hr ⟨⟨i,hi⟩,⟨a,ha⟩⟩ ⟨⟨u,hu⟩,⟨j,hj⟩⟩
    obtain ⟨hib,hix⟩ := mem_inter.mp hi
    obtain ⟨hab,hax⟩ := mem_inter.mp ha
    obtain ⟨hub,hux⟩ := mem_inter.mp hu
    obtain ⟨hjb,hjx⟩ := mem_inter.mp hj
    have hp := hc (i,j,u) (triples_mem i j u (h i) (h j) (h u))
    rw [survey_eq hw] at hp
    obtain ⟨⟨h₁,h₂,h₃,_⟩,hs⟩ := least_spec hw hl (show Admits T i j {u} X from
      ⟨hix,mem_compl.mp hjx,singleton_subset_iff.mpr hux,hr⟩)
    exact hp ⟨⟨i,mem_inter.mpr ⟨hib,h₁⟩⟩,
      ⟨a,mem_inter.mpr ⟨hab,mem_compl.mpr (fun hh => mem_compl.mp hax (hs hh))⟩⟩⟩
      ⟨⟨u,mem_inter.mpr ⟨hub,singleton_subset_iff.mp h₃⟩⟩,
        ⟨j,mem_inter.mpr ⟨hjb,mem_compl.mpr h₂⟩⟩⟩
  · rintro hc ⟨i,j,u⟩ _
    rw [survey_eq hw]
    rcases least_cases T w i j {u} with h|h
    · simp [h,CutsBoth]
    exact hc _ h.2.2.2

def threshold (c : Survey I) (i j : I) (s : ℕ) :=
  univ.filter fun u => (c (i,j,u)).card ≤ s

theorem recover_side (hw : w.toFinset = univ) (hl : LinkedAt T 2) (hb : StrongSide T 2 B)
    {i j : I} (hi : i ∈ B) (hj : j ∉ B) :
    threshold ((survey w).run (oracle T)) i j B.card = B := by
  ext u
  rw [threshold,mem_filter,survey_eq hw,and_iff_right (mem_univ _)]
  constructor
  · intro hs
    by_contra hu
    rcases least_cases T w i j {u} with he|⟨hx,hy,hz,hr⟩
    · rw [he] at hs
      exact hu ((eq_of_subset_of_card_le (subset_univ B) hs).symm ▸ mem_univ u)
    let X := (least w i j {u}).run (oracle T)
    have hsub : B ⊆ X := by
      intro a ha
      by_contra hn
      exact hb.2.2.2 X hr
        ⟨⟨i,mem_inter.mpr ⟨hi,hx⟩⟩,⟨a,mem_inter.mpr ⟨ha,mem_compl.mpr hn⟩⟩⟩
        ⟨⟨u,mem_inter.mpr ⟨mem_compl.mpr hu,singleton_subset_iff.mp hz⟩⟩,
          ⟨j,mem_inter.mpr ⟨mem_compl.mpr hj,mem_compl.mpr hy⟩⟩⟩
    exact hu ((eq_of_subset_of_card_le hsub hs).symm ▸ singleton_subset_iff.mp hz)
  · intro hu
    exact card_le_card (least_spec hw hl (show Admits T i j {u} B from
      ⟨hi,hj,singleton_subset_iff.mpr hu,hb.2.2.1.le⟩)).2

end TTOrder.Prepare
