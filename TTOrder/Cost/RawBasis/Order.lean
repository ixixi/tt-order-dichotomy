module

public import TTOrder.Cost.RawBasis.Passes
public import TTOrder.Upper.Components.Paths

/-! A proposed permutation can be tested with no auxiliary witness.
At width one it suffices to use the supplied order. -/

@[expose] public section
namespace TTOrder.RawBasis

open Local Oracle Fixed Encoding
variable {K I : Type} [Field K] [Fintype I] [DecidableEq I] {n : I → ℕ}
  {guard : Rows K → Rows K}

theorem width_one (T : Tensor K n) :
    HasOrder T 1 ↔ ∀ S, cutRank T S ≤ 1 := by
  constructor
  · intro h
    by_cases ht : T = 0
    · simp [ht,cutRank_zero]
    obtain ⟨w,hw⟩ := (reach_univ_iff T le_rfl).mpr h
    have bound (a : I) : cutRank T {a} = 1 := by
      obtain ⟨l,r,he⟩ := List.mem_iff_append.mp ((hw.mem a).mpr (by simp))
      have hn := hw.2.1
      rw [he,List.nodup_append] at hn
      have ha : a ∉ l := fun h => hn.2.2 a h a List.mem_cons_self rfl
      have hl := hw.2.2.2 l.length (by simp [he])
      have hr := hw.2.2.2 (l.length+1) (by simp [he])
      rw [prefix_succ (by simp [he])] at hr
      simp [cutAt,he] at hl hr
      have e : cutRank T l.toFinset = 1 := Nat.le_antisymm hl (cutRank_pos ht _)
      have hi := (rank_one_inter ht ((cutRank_compl T _).trans e)
        (insert a l.toFinset)).trans hr
      have eq : insert a l.toFinset ∩ l.toFinsetᶜ = {a} := by
        ext i
        by_cases h : i = a <;> simp [h,ha]
      rw [eq] at hi
      exact Nat.le_antisymm hi (cutRank_pos ht _)
    intro S
    induction S using Finset.induction_on with
    | empty => exact cutRank_empty_le_one _
    | @insert i s _ ih =>
      rw [← Finset.singleton_union]
      exact (rank_one_union ht (bound i) s).trans ih
  · exact fun h => ⟨Finset.univ.toList, Finset.nodup_toList _, Finset.toList_toFinset _,
      fun _ _ _ => h _⟩

variable [DecidableEq K]

noncomputable def order (b : ℕ) (guard : Rows K → Rows K) (u : Flat.Data K) (p : List ℕ) : Bool :=
  valid u.length p && (List.range (p.length+1)).all fun i =>
    passes (b+1) guard u (p.take i)

theorem order_iff (X : Input K) (p : List ℕ) {b : ℕ} (hb : 1 ≤ b)
    (hc : ∀ l : List ℕ, passes (b+1) guard (Flat.data X.train) l = true ↔
      cutRank X.eval (side X.d l) ≤ b) :
    order b guard (Flat.data X.train) p = true ↔
      ∃ w : List (Fin X.d), w.map Fin.val = p ∧ Fits X.eval b w := by
  simp only [order,Flat.length,List.length_finRange,Bool.and_eq_true,List.all_eq_true,
    List.mem_range,Nat.lt_succ_iff]
  constructor
  · rintro ⟨hp,hf⟩
    obtain ⟨w,hn,hu,rfl⟩ := valid_decode _ X.nonempty _ hp
    refine ⟨w,rfl,(walk_univ_iff _ hb).mp ⟨Finset.empty_subset _,hn,by simpa,?_⟩⟩
    intro i hi
    have h := (hc _).mp (hf i (by simpa using hi))
    simpa only [← List.map_take,side_map,cutAt,Finset.empty_union] using h
  · rintro ⟨w,rfl,hw'⟩
    refine ⟨valid_encode _ hw'.1 hw'.2.1,fun i hi => ?_⟩
    apply (hc _).mpr
    simpa only [← List.map_take,side_map,cutAt,Finset.empty_union] using
      ((walk_univ_iff _ hb).mpr hw').2.2.2 i (by simpa using hi)

theorem supplied (X : Input K)
    (hc : ∀ l : List ℕ, passes 2 guard (Flat.data X.train) l = true ↔
      cutRank X.eval (side X.d l) ≤ 1) :
    order 1 guard (Flat.data X.train) (List.range (Flat.data X.train).length) = true ↔
    HasOrder X.eval 1 := by
  rw [order_iff _ _ le_rfl hc,Flat.length,List.length_finRange]
  constructor
  · rintro ⟨w,_,h⟩
    exact ⟨w,h⟩
  · intro h
    exact ⟨List.finRange X.d,range_pos _,List.nodup_finRange _,List.toFinset_finRange _,
      fun _ _ _ => (width_one _).mp h _⟩

end TTOrder.RawBasis
