module

public import TTOrder.Cost.FlatBook.Code

/-! Canonical key operations and totalization of the rank table. -/

@[expose] public section
namespace TTOrder.FlatBook
open Queue Finset

variable {I K : Type} [DecidableEq I] (v : View I)

abbrev ground := v.order.map v.name

omit [DecidableEq I] in
theorem ground_mem (i : I) : v.name i ∈ ground v :=
  List.mem_map_of_mem (v.cover i)

omit [DecidableEq I] in
theorem ground_preimage {j : ℕ} (h : j ∈ ground v) : ∃ i, v.name i = j := by
  obtain ⟨i,_,hi⟩ := List.mem_map.mp h
  exact ⟨i,hi⟩

theorem singleton (i : I) : v.key {i} = [v.name i] := by
  have h : (v.key {i}).length = 1 := by rw [v.length,card_singleton]
  obtain ⟨j,hj⟩ := List.length_eq_one_iff.mp h
  have hm := (v.mem {i} i).mpr (mem_singleton_self i)
  rw [hj,List.mem_singleton] at hm
  rw [hj,hm]

theorem key_filter (P : ℕ → Bool) (S : Finset I)
    (h : ∀ i, P (v.name i) = true ↔ i ∈ S) :
    (ground v).filter P = v.key S := by
  unfold ground View.key
  rw [List.filter_map]
  congr 1
  exact List.filter_congr fun i _ => Bool.eq_iff_iff.mpr
    ((h i).trans (by simp))

theorem nonempty (S : Finset I) : v.key S ≠ [] ↔ S.Nonempty := by
  rw [← List.length_pos_iff, v.length,card_pos]

theorem any_key (S : Finset I) (P : ℕ → Bool) :
    (v.key S).any P = true ↔ ∃ i ∈ S, P (v.name i) = true := by
  rw [List.any_eq_true]
  constructor
  · rintro ⟨j,hj,h⟩
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hj
    exact ⟨i,(v.mem _ _).mp hj,h⟩
  · rintro ⟨i,hi,h⟩
    exact ⟨_,(v.mem _ _).mpr hi,h⟩

theorem add_key (i : I) (U : Finset I) :
    add (ground v) (v.name i) (v.key U) = v.key (insert i U) := by
  exact key_filter v _ _ fun j => by simp [v.mem,v.name.injective.eq_iff]

theorem diff_key (U V : Finset I) :
    diff (ground v) (v.key U) (v.key V) = v.key (U \ V) := by
  exact key_filter v _ _ fun j => by simp [v.mem]

theorem meets_key (U V : Finset I) :
    meets (v.key U) (v.key V) = true ↔ (U ∩ V).Nonempty := by
  rw [meets,any_key]
  simp [v.mem,Finset.Nonempty]

theorem contained_key (U V : Finset I) :
    contained (v.key U) (v.key V) = true ↔ U ⊆ V := by
  simp only [contained,List.all_eq_true,decide_eq_true_eq]
  constructor
  · exact fun h i hi => (v.mem _ _).mp (h _ ((v.mem _ _).mpr hi))
  · intro h j hj
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hj
    exact (v.mem _ _).mpr (h ((v.mem _ _).mp hj))

variable [Fintype I]

theorem cover : v.order.toFinset = univ := by ext; simp [v.cover]

theorem ground_key : v.key univ = ground v := by simp [View.key,ground]

theorem ground_length : (ground v).length = Fintype.card I := by
  rw [← ground_key,v.length,card_univ]

theorem any_ground (P : ℕ → Bool) :
    (ground v).any P = true ↔ ∃ i, P (v.name i) = true := by
  rw [← ground_key,any_key]
  simp

omit [DecidableEq I] [Fintype I] in
theorem all_ground (P : ℕ → Bool) :
    (ground v).all P = true ↔ ∀ i, P (v.name i) = true := by
  simp [ground,List.all_eq_true,v.cover]

theorem neg_key (U : Finset I) : neg (ground v) (v.key U) = v.key Uᶜ := by
  exact key_filter v _ _ fun j => by simp [v.mem]

theorem rest_key (U V : Finset I) :
    rest (ground v) (v.key U) (v.key V) = v.key (U ∪ V)ᶜ := by
  exact key_filter v _ _ fun j => by simp [v.mem]

variable [Field K] {n : I → ℕ} {v} {T : Tensor K n} {r : Ask}

def Accurate (v : View I) (T : Tensor K n) (r : Ask) :=
  ∀ S R, Disjoint S R → r (v.key S) (v.key R) = min (partialRank T S R) 5

theorem Accurate.test_key (h : Accurate v T r) (L R : Finset I) :
    test r (v.key L) (v.key R) = Product.test T L R := by
  unfold test
  simp only [meets_key]
  change _ = min (partialRank T L R) 5
  split
  next hh =>
    have hd : ¬ Disjoint L R := by
      obtain ⟨i,hi⟩ := hh
      exact fun he => disjoint_left.mp he (mem_inter.mp hi).1 (mem_inter.mp hi).2
    rw [partialRank,dite_eq_right hd]; rfl
  next hh =>
    exact h L R (disjoint_left.mpr fun i hi hj => hh ⟨i,mem_inter.mpr ⟨hi,hj⟩⟩)

theorem Accurate.cut_key (h : Accurate v T r) (U : Finset I) :
    cut (ground v) r (v.key U) = min (cutRank T U) 5 := by
  rw [cut,neg_key,h _ _ disjoint_compl_right,partialRank_compl]

end TTOrder.FlatBook
