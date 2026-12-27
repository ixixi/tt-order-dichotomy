module

public import TTOrder.Cost.Queue.Rating

/-! The block of maximum score is removable. The words produced by
the table may differ from those chosen by an abstract high search. -/

@[expose] public section
namespace TTOrder.Queue
open Finset Search Repair Selection Product Module

variable {I K : Type} [DecidableEq I] [Fintype I] [Field K] {n : I → ℕ}
  {v : View I} {T : Tensor K n} {J L R S H : Finset I} {k : ℕ} {m : Memo I}
  {F : Finset (Finset I)} {p : Pivot T (outer T L R S) Sᶜ (cutRank T S)}
  {A : Subalgebra K (Matrix (Fin (cutRank T S)) (Fin (cutRank T S)) K)}
  {hf : UniformFamily p.V (family T L R S) F A} {l : Batch} {a : Word → Row}
  {B Z : Finset I}

omit [Fintype I] in
theorem patch_map (v : View I) (w : List I) (B : Finset I) (i : ℕ) (u t : List I) :
    patch (w.map v.name) (v.key B) i (u.map v.name) (t.map v.name) =
      (spliceOrder w B i u t).map v.name := by
  have he (q : List I) : minus (q.map v.name) (v.key B) = (skip B q).map v.name := by
    unfold minus skip
    rw [List.filter_map]
    simp [Function.comp_def,v.mem]
  simp only [patch,spliceOrder,List.map_append,← List.map_take,← List.map_drop,he]

theorem Rated.short (ha : Rated v hf m a) :
    ∃ o, Short hf o ∧ ∀ B ∈ F, ∀ τ, (o B τ).map v.name ∈ pool (a (v.key B)) := by
  have h (B : Finset I) (τ : Kind K A) : ∃ w : List I,
      B ∈ F → (Viable hf B τ → Internal hf B τ w) ∧
        w.length ≤ Fintype.card I ∧ w.map v.name ∈ pool (a (v.key B)) := by
    by_cases hb : B ∈ F
    · by_cases hv : Viable hf B τ
      · obtain ⟨w,he,hm⟩ := ha.2.1 B hb τ hv
        exact ⟨w,fun _ => ⟨fun _ => he,Walk.length_bound he,hm⟩⟩
      · exact ⟨[],fun _ => ⟨fun hv' => (hv hv').elim,Nat.zero_le _,List.mem_cons_self⟩⟩
    exact ⟨[],fun h' => (hb h').elim⟩
  choose o ho using h
  exact ⟨o,⟨fun B hb τ => (ho B τ hb).1,fun B hb τ => (ho B τ hb).2.1⟩,
    fun B hb τ => (ho B τ hb).2.2⟩

theorem Rated.instruction (ha : Rated v hf m a) (hl : Lists l v F)
    (hw : Witness T L R S) (hj : J ⊆ L) (hn : Window.NoSingle T J S) (hd : finrank K A ≤ 3) :
    ∃ b, Rule T m J H S k b ∧ Match v T J (restore (v.key S) l a) b := by
  classical
  have hy := Prepare.labels_full hf hd
  have hne : F.Nonempty := card_pos.mp (by rw [hf.card]; unfold familySize; split_ifs <;> decide)
  obtain ⟨Z,hz,hZ,hmax⟩ := hl.maximizer hne a
  obtain ⟨o,ho,hmem⟩ := ha.short
  have hm : ∀ B ∈ F, (below hf m (Prepare.labels A).toFinset B).card ≤
      (below hf m (Prepare.labels A).toFinset Z).card := fun B hb => by
    rw [← ha.score_eq hl hb,← ha.score_eq hl hz]
    exact hmax B hb
  refine ⟨_,.restore hw hj hn hf hd hy hz hm ho,?_⟩
  simp only [restore,hZ,v.minus_eq]
  constructor
  · intro y
    simp [step,eq_comm]
  · intro Y _ w _ z h
    obtain ⟨⟨⟨B,τ⟩,i⟩,hp,rfl⟩ := mem_image.mp h
    obtain ⟨hx,hi⟩ := mem_product.mp hp
    have hb := (mem_product.mp hx).1
    refine List.mem_flatMap.mpr ⟨_,hl.mem_key.mpr hb,List.mem_flatMap.mpr
      ⟨i,List.mem_range.mpr (by simpa using hi),List.mem_flatMap.mpr
        ⟨_,hmem B hb τ,List.mem_map.mpr ⟨_,hmem Z hz τ,patch_map ..⟩⟩⟩⟩

end TTOrder.Queue
