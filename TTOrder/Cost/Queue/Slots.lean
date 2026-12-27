module

public import TTOrder.Cost.Queue.Restore

/-! Relate a computed row to the tests on internal orders.
A successful slot carries an order in one of the two orientations.
Either orientation suffices for the pool of candidates. -/

@[expose] public section
namespace TTOrder.Queue
open Finset Search Selection Product Module

variable {I K : Type} [DecidableEq I] [Fintype I] [Field K] {n : I → ℕ}
  {v : View I} {T : Tensor K n} {J L R S : Finset I} {m : Memo I} {M : Store}
  {f : Prepare.Values I} {F : Finset (Finset I)}
  {p : Pivot T (outer T L R S) Sᶜ (cutRank T S)}
  {A : Subalgebra K (Matrix (Fin (cutRank T S)) (Fin (cutRank T S)) K)}
  {hf : UniformFamily p.V (family T L R S) F A}
  {B : Finset I} {τ : Kind K A} {a : Batch}

def SlotOk (v : View I) (hf : UniformFamily p.V (family T L R S) F A)
    (m : Memo I) (B : Finset I) (τ : Kind K A) (a : Batch) :=
  (!decide (a = [])) = (request hf m B τ).isSome ∧
  a.length ≤ 1 ∧ (Viable hf B τ → ∃ w, Internal hf B τ w ∧ (w.map v.name ∈ a ∨ w.reverse.map v.name ∈ a))

theorem SlotOk.into {l : Row} (h : SlotOk v hf m B τ a) (hl : a ∈ l) (hv : Viable hf B τ) :
    ∃ w, Internal hf B τ w ∧ w.map v.name ∈ pool l := by
  obtain ⟨w,hw,hm⟩ := h.2.2 hv
  refine ⟨w,hw,List.mem_cons_of_mem _ (List.mem_append.mpr ?_)⟩
  rcases hm with h₁|h₂
  · exact .inl (List.mem_flatten.mpr ⟨a,hl,h₁⟩)
  exact .inr (List.mem_map.mpr ⟨_,List.mem_flatten.mpr ⟨a,hl,h₂⟩,by simp⟩)

theorem SlotOk.dual (h : SlotOk v hf m B .regular a) (h₃ : finrank K A = 3) :
    SlotOk v hf m B .dual a := by
  constructor
  · rw [h.1]
    simp [request,h₃,Auxiliary.dualRun]
  · refine ⟨h.2.1,?_⟩
    rintro ⟨_,u,hu⟩
    have hv : Viable hf B .regular :=
      ⟨trivial,u.reverse,(reverse_regular hf B _).mp (by simpa using hu)⟩
    obtain ⟨w,hw,he⟩ := h.2.2 hv
    exact ⟨w.reverse,(reverse_regular hf B w).mpr hw,by simpa using he.symm⟩

variable [Infinite K] (ht : T ≠ 0) (single : ∀ i j, SameComponent T i j)
    (hw : Witness T L R S) (hj : J ⊆ L) (hd : finrank K A ≤ 3)
    (hm : Decoded v T M (S \ J).card m f)
include ht single hw hj hm

include hd in
theorem slot_search (hb : B ∈ F) (hτ : letI : CommRing A := hf.commRing; Legal τ)
    (h : ∃ o, Correct (Selection.test hf B τ) ∅ B o ∧ a = word v o) :
    SlotOk v hf m B τ a := by
  obtain ⟨o,hc,rfl⟩ := h
  have he : Reach (Selection.test hf B τ) 4 ∅ B ↔ Viable hf B τ :=
    ⟨fun h => ⟨hτ,h⟩,fun h => h.2⟩
  have hq := detected hf m ht single hw hj hd hm.1 hb τ hτ
  cases o with
  | none =>
    have hn := mt he.mpr (hc.2.mp rfl)
    exact ⟨Bool.eq_iff_iff.mpr (by simp [word,hq,hn]),by simp [word],fun h => (hn h).elim⟩
  | some w =>
    have hh := hc.1 w rfl
    have hv := he.mp ⟨_,hh⟩
    exact ⟨Bool.eq_iff_iff.mpr (by simp [word,hq,hv]),by simp [word],fun _ =>
      ⟨w,hh,.inl (by simp [word])⟩⟩

theorem slot_read (hb : B ∈ F) (h₂ : finrank K A = 2) :
    SlotOk v hf m B .regular (read M (v.key B)).2.2 := by
  have hx : (F.erase B).Nonempty := by
    have hc := card_erase_add_one hb
    rw [hf.card,h₂,show familySize 2 = 15 from rfl] at hc
    exact card_pos.mp (by omega)
  obtain ⟨hne,hx'⟩ := mem_erase.mp hx.choose_spec
  have g := regular_interval_at hw ht single hf h₂ hb hx' hne
  have hr := regular_smaller hw hj hf hb hx' g
  rw [g.boundary.diff] at hr
  have hs : Usable T B := ⟨g.strong,_,_,g.boundary⟩
  have hy := request_regular hf m ht single hw hj (by omega) hm.1 hb
  have hu : request hf m B .regular = f B ∨
      request hf m B .regular = (f B).map List.reverse := by
    rw [request,dite_eq_right (by omega : ¬ finrank K A = 3),dite_eq_left hx,
      hm.2.1 B hr hs,Interval.ask]
    split <;> simp
  rw [hm.2.2 B hr hs]
  constructor
  · rcases hu with h|h <;> rw [h] <;> cases f B <;> simp [word]
  · refine ⟨by cases f B <;> simp [word],?_⟩
    intro hv
    obtain ⟨w,he⟩ := Option.ne_none_iff_exists'.mp (mt hy.2.mp (not_not.mpr hv))
    refine ⟨w,hy.1 _ he,?_⟩
    rcases hu with h|h
    · exact .inl (by simp [h.symm,he,word])
    · rw [h,Option.map_eq_some_iff] at he
      obtain ⟨u,hf',rfl⟩ := he
      exact .inr (by simp [word,hf'])

end TTOrder.Queue
