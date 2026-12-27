module

public import TTOrder.Upper.Selection.Characters
public import TTOrder.Upper.Selection.Block

/-! The successful internal orders include both end tests. In particular
a recovered order can be used as a walk without any endpoint convention. -/

@[expose] public section
namespace TTOrder.Selection

open Module Product Frozen

private theorem side_rank {K U N : Type} [Field K] [Fintype U] [Fintype N]
    (P : U → U → Matrix N N K) (a : U)
    (h : (∀ x y, P x y = P a y) ∨ (∀ x y, P x y = P x a)) :
    (blocks P).rank ≤ Fintype.card N := by
  rcases h with h | h
  · let Q := Matrix.of fun i (j : U × N) => P a j.1 i j.2
    have e : blocks P = Q.submatrix Prod.snd id := by
      ext ⟨x,i⟩ ⟨y,j⟩
      exact congrArg (fun M => M i j) (h x y)
    rw [e]
    exact (Q.rank_submatrix_le ..).trans Q.rank_le_card_height
  · let Q := Matrix.of fun (i : U × N) j => P i.1 a i.2 j
    have e : blocks P = Q.submatrix id Prod.snd := by
      ext ⟨x,i⟩ ⟨y,j⟩
      exact congrArg (fun M => M i j) (h x y)
    rw [e]
    exact (Q.rank_submatrix_le ..).trans Q.rank_le_card_width

section Ends

variable {U K A : Type} [Field K] [CommRing A] [Algebra K A] [FiniteDimensional K A]
  [Fintype U] {f : U → U → A} {a : U}

private theorem end_regular (K : Type) [Field K] [Algebra K A] [FiniteDimensional K A]
    (h : (∀ x y, f x y = f a y) ∨ (∀ x y, f x y = f x a)) :
    regularRank K f ≤ finrank K A := by
  let b := finBasis K A
  have e := side_rank (fun i j => LinearMap.toMatrix b b (Algebra.lmul K A (f i j))) a
  rw [Fintype.card_fin] at e
  exact e (h.imp (fun h x y => by rw [h x y]) (fun h x y => by rw [h x y]))

theorem end_rank (ha : finrank K A ≤ 3) {t : Kind K A} (ht : Legal t)
    (h : (∀ x y, f x y = f a y) ∨ (∀ x y, f x y = f x a)) :
    rank f t ≤ 3 := by
  cases t with
  | regular => exact (end_regular K h).trans ha
  | dual =>
    exact (end_regular K (f := Function.swap f) (a := a)
      (h.symm.imp (fun h x y => h y x) (fun h x y => h y x))).trans ha
  | plus χ =>
    let d := Basis.singleton PUnit K
    have hx := side_rank (fun i j => LinearMap.toMatrix d d (Algebra.lmul K K (χ (f i j)))) a
      (h.imp (fun h x y => by rw [h x y]) (fun h x y => by rw [h x y]))
    change testRank d (fun i j => Algebra.lmul K K (χ (f i j))) ≤ _ at hx
    rw [line_rank (fun i j => χ (f i j)),Fintype.card_punit] at hx
    exact (Nat.add_le_add (end_regular K h) hx).trans (by rw [show finrank K A = 2 from ht])

end Ends

variable {I K : Type} [Fintype I] [DecidableEq I] [Field K]
  {n : I → ℕ} {T : Tensor K n} {C D : Finset I} {k : ℕ}
  {p : Pivot T C D k} {H F : Finset (Finset I)}
  {A : Subalgebra K (Matrix (Fin k) (Fin k) K)}
  (hf : UniformFamily p.V H F A) {B : Finset I} {w : List I}

noncomputable def test (B : Finset I) (t : Kind K A) (Q : Finset I) : ℕ :=
  letI : CommRing A := hf.commRing
  rank (block hf B Q) t

def Internal (B : Finset I) (t : Kind K A) (w : List I) : Prop :=
  Walk (test hf B t) 4 ∅ B w

def Viable (B : Finset I) (t : Kind K A) : Prop :=
  letI : CommRing A := hf.commRing
  Legal t ∧ ∃ w, Internal hf B t w

theorem test_inter (B Q : Finset I) (t : Kind K A) :
    test hf B t (B ∩ Q) = test hf B t Q := by
  unfold test
  rw [block_inter]

theorem of_interior {t : Kind K A} (ha : finrank K A ≤ 3)
    (ht : letI : CommRing A := hf.commRing; Legal t)
    (hn : w.Nodup) (he : w.toFinset = B)
    (hg : ∀ j, 0 < j → j < w.length → test hf B t (w.take j).toFinset ≤ 4) :
    Internal hf B t w := by
  let : CommRing A := hf.commRing
  refine ⟨Finset.empty_subset _, hn, by simp [he], ?_⟩
  intro j hj
  simp only [cutAt, Finset.empty_union]
  rcases Nat.eq_zero_or_pos j with h | h
  · rw [h,List.take_zero,List.toFinset_nil]
    apply le_trans (end_rank (f := block hf B ∅) (a := fun _ => none) ha ht ?_) (by decide)
    left
    intro x y
    by_cases hb : B ∈ F
    · apply Subtype.ext
      rw [block_val hf hb,block_val hf hb]
      exact p.congr_factor fun i _ => by simp [splice]
    simp [block,hb]
  rcases hj.eq_or_lt with h' | h'
  · rw [h',List.take_length, he]
    apply le_trans (end_rank (f := block hf B B) (a := fun _ => none) ha ht ?_) (by decide)
    right
    intro x y
    by_cases hb : B ∈ F
    · apply Subtype.ext
      rw [block_val hf hb,block_val hf hb]
      exact p.congr_factor fun i hi => by simp [splice,hi]
    simp [block,hb]
  exact hg _ h h'

theorem plus_regular (χ : A →ₐ[K] K) (h : Internal hf B (.plus χ) w) :
    Internal hf B .regular w := by
  refine ⟨h.1,h.2.1,h.2.2.1,fun j hj => ?_⟩
  exact le_trans (Nat.le_add_right _ _) (h.2.2.2 j hj)

theorem reverse_regular (B : Finset I) (w : List I) :
    Internal hf B .dual w.reverse ↔ Internal hf B .regular w := by
  have aux (u : List I) (t s : Kind K A) (hu : Internal hf B t u)
      (he : ∀ Q, test hf B s (B \ Q) = test hf B t Q) :
      Internal hf B s u.reverse := by
    refine ⟨hu.1,by simpa using hu.2.1,by simpa using hu.2.2.1,?_⟩
    intro j _
    let i := u.length - j
    have eq : cutAt ∅ u.reverse j = B \ cutAt ∅ u i := by
      have hn : ((u.take i) ++ u.drop i).Nodup := by simpa using hu.2.1
      ext x
      simp only [cutAt,List.take_reverse,List.toFinset_reverse,Finset.empty_union,
        List.mem_toFinset, Finset.mem_sdiff]
      have hd : x ∈ u.take i → x ∉ u.drop i := fun hx => List.disjoint_left.mp hn.disjoint hx
      have hx : x ∈ u.take i ∨ x ∈ u.drop i ↔ x ∈ B := by
        rw [← List.mem_append,List.take_append_drop]
        simpa using hu.mem x
      change x ∈ u.drop i ↔ x ∈ B ∧ x ∉ u.take i
      tauto
    rw [eq,he]
    exact hu.2.2.2 _ (Nat.sub_le _ _)
  constructor
  · intro h
    simpa using aux _ .dual .regular h (by intro Q; simp only [test,block_flip,rank])
  · intro h
    exact aux _ .regular .dual h (by intro Q; simp only [test,block_flip,rank])

end TTOrder.Selection
