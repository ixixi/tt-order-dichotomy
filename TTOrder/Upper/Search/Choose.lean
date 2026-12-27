module

public import TTOrder.Upper.Search.Orders

/-! Inclusion of the observed lists gives the required deletion
criterion. In dimension three a redundant reversed slot does not
affect the comparisons. -/

@[expose] public section
namespace TTOrder.Search

open Finset Selection Product Module Repair

variable {I K : Type} [Fintype I] [DecidableEq I] [Field K]
  {n : I → ℕ} {T : Tensor K n} {J L R S B Z : Finset I}
  {F : Finset (Finset I)}
  {p : Pivot T (outer T L R S) Sᶜ (cutRank T S)}
  {A : Subalgebra K (Matrix (Fin (cutRank T S)) (Fin (cutRank T S)) K)}
  (hf : UniformFamily p.V (family T L R S) F A)
  (m : Memo I) {Y : Finset (Kind K A)}

noncomputable def observed (Y : Finset (Kind K A)) (B : Finset I) :=
  Y.filter (fun τ => (request hf m B τ).isSome)

open scoped Classical in
noncomputable def below (Y : Finset (Kind K A)) (Z : Finset I) :=
  F.filter (fun B => observed hf m Y B ⊆ observed hf m Y Z)

variable [Infinite K]
  (ht : T ≠ 0) (single : ∀ i j, SameComponent T i j)
  (hw : Witness T L R S) (hj : J ⊆ L) (ha : finrank K A ≤ 3)
  (hm : Ready T m (S \ J).card)
include ht single hw hj ha hm

theorem detected (hb : B ∈ F) (τ : Kind K A)
    (hτ : letI : CommRing A := hf.commRing; Legal τ) :
    (request hf m B τ).isSome ↔ Viable hf B τ := by
  rw [Option.isSome_iff_ne_none, ne_eq,
    (request_correct hf m ht single hw hj ha hm hb τ hτ).2,not_not]

theorem observed_mono (hb : B ∈ F) (hz : Z ∈ F)
    (h : Includes (Viable hf) B Z) (τ : Kind K A) :
    (request hf m B τ).isSome → (request hf m Z τ).isSome := by
  have move (t : Kind K A) (hle : letI : CommRing A := hf.commRing; Legal t) :
      (request hf m B t).isSome → (request hf m Z t).isSome := by
    rw [detected hf m ht single hw hj ha hm hb _ hle,
        detected hf m ht single hw hj ha hm hz _ hle]
    exact h t
  cases τ with
  | regular => exact move _ trivial
  | plus χ =>
    by_cases he : finrank K A = 2
    · exact move _ he
    simp [request,he]
  | dual =>
    have hr := move .regular trivial
    by_cases he : finrank K A = 3
    · simpa only [request,he,dite_true,Auxiliary.dualRun,Option.isSome_map] using hr
    simp [request,he]

theorem below_eq (hy : Covers hf Y) (hz : Z ∈ F) :
    below hf m Y Z = dominated F (Viable hf) Z := by
  classical
  ext B
  rw [below,mem_filter,dominated_mem]
  refine and_congr_right fun hb => ⟨fun h τ hτ => ?_,fun h τ hτ => ?_⟩
  · apply (detected hf m ht single hw hj ha hm hz τ hτ.1).mp
    exact (mem_filter.mp (h (mem_filter.mpr ⟨hy.2 B hb τ hτ,
      (detected hf m ht single hw hj ha hm hb τ hτ.1).mpr hτ⟩))).2
  · obtain ⟨hτ,hr⟩ := mem_filter.mp hτ
    exact mem_filter.mpr ⟨hτ,observed_mono hf m ht single hw hj ha hm hb hz h τ hr⟩

/-- Any maximizer works, with ties broken before the child is visited. -/
theorem delete_with (hn : Window.NoSingle T J S) (hy : Covers hf Y) (hz : Z ∈ F)
    (hmax : ∀ B ∈ F, (below hf m Y B).card ≤ (below hf m Y Z).card) :
    ∀ orders, Short hf orders → Valid (cutRank T) J S (step (S \ Z) (trials hf hy orders Z)) := by
  have he (B) (hb : B ∈ F) := below_eq hf m ht single hw hj ha hm hy hb
  have hscore := max_score hf ha Z (fun B hb => by
    simpa only [he B hb,he Z hz] using hmax B hb)
  have hr := repair_at ht hw hj hn hf ha hz (D := dominated F (Viable hf) Z)
    (fun _ h => ((dominated_mem ..).mp h).1)
    ((dominated_mem ..).mpr ⟨hz,fun _ => id⟩)
    hscore (fun _ h => ((dominated_mem ..).mp h).2)
  obtain ⟨hl,hs,heq,htest⟩ := hr
  intro orders ho
  apply step_valid _ hl hs heq.mp
  intro w h
  obtain ⟨hc,hv⟩ := htest Y hy _ ho.1 w h
  exact ⟨hc,fun _ hu => trials_length hf hy ho hz h.length_bound hu,hv⟩

theorem delete_largest (hn : Window.NoSingle T J S) (hy : Covers hf Y) (hz : Z ∈ F)
    (hmax : ∀ B ∈ F, (below hf m Y B).card ≤ (below hf m Y Z).card) :
    Valid (cutRank T) J S (step (S \ Z) (trials hf hy (lists hf m) Z)) := by
  exact delete_with hf m ht single hw hj ha hm hn hy hz hmax _ (lists_short hf m ht single hw hj ha hm)

end TTOrder.Search
