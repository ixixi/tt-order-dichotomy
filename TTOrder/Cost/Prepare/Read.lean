module

public import TTOrder.Cost.Prepare.Ratings
public import TTOrder.Cost.Characters

/-! At most 72 requests are needed. The two-dimensional regular slot
looks up an interval already solved. The other slots evaluate the
three-dimensional auxiliary trains. -/

@[expose] public section
namespace TTOrder.Prepare
open Search Finset Product Selection Repair Module Auxiliary

variable {I K : Type} [DecidableEq I] [Fintype I] [Field K] {n : I → ℕ}
  {w : List I} {T : Tensor K n} {L R S : Finset I} {j : ℕ}

abbrev Values (I : Type) := Finset I → Option (List I)

def Lookup (T : Tensor K n) (m : Memo I) (v : Values I) (F : Finset (Finset I)) :=
  ∀ B ∈ F, v B = Search.run (cutRank T) (m B).left (m B).rightᶜ (m B).plan

def orient (m : Memo I) (v : Values I) (B X : Finset I) :=
  let Y := (X ∪ B)ᶜ
  if ((m B).left ∩ X).Nonempty ∧ ((m B).right ∩ Y).Nonempty then v B
  else (v B).map List.reverse

noncomputable def regular (m : Memo I) (v : Values I) (F : Finset (Finset I)) (B : Finset I) :=
  if hx : (F.erase B).Nonempty then orient m v B hx.choose else none

variable {A : Subalgebra K (Matrix (Fin j) (Fin j) K)}

noncomputable def labels (A : Subalgebra K (Matrix (Fin j) (Fin j) K)) :
    List (Kind K A) :=
  if h : finrank K A = 2 then .regular :: (Characters.chars A h).map .plus
  else [.regular,.dual]

variable {F H : Finset (Finset I)} {p : Pivot T L R j}

theorem labels_size (hf : UniformFamily p.V H F A) (hd : finrank K A ≤ 3) :
    F.card * (labels A).length ≤ 72 := by
  rw [hf.card,labels]
  split
  next h =>
    have hc := Characters.length_chars A h
    rw [h,show familySize 2 = 15 from rfl,List.length_cons,List.length_map]
    omega
  next h =>
    have := hf.lower
    rw [show finrank K A = 3 by omega]
    exact Nat.le_refl 72

open scoped Classical in
theorem labels_full {p : Pivot T (outer T L R S) Sᶜ (cutRank T S)}
    {A : Subalgebra K (Matrix (Fin (cutRank T S)) (Fin (cutRank T S)) K)}
    (hf : UniformFamily p.V (family T L R S) F A) (hd : finrank K A ≤ 3) :
    Full hf (labels A).toFinset := by
  refine ⟨(Nat.mul_le_mul_left _ (List.toFinset_card_le _)).trans (labels_size hf hd),?_⟩
  intro τ h
  rw [List.mem_toFinset,labels]
  cases τ with
  | regular => split <;> simp
  | plus χ =>
    have he : finrank K A = 2 := h
    rw [dite_eq_left he]
    exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨χ,Characters.mem_chars A he χ,rfl⟩)
  | dual =>
    have he : finrank K A = 3 := h.1
    rw [dite_eq_right (by omega)]
    simp

variable [DecidableEq K] (C : Train K n w 1) (P : Pivot C.eval L R j)
  (m : Memo I) (v : Values I)

noncomputable def aux (B : Finset I) (t : Three K A) :=
  let a := SweepWork.play (Compressed.build C P B t) (query B)
  (a.1.map Auxiliary.decode,a.2)

noncomputable def read (F : Finset (Finset I)) (B : Finset I) :
    Kind K A → Option (List I) × ℕ
  | .regular =>
    if h : finrank K A = 3 then aux C P B (.regular h)
    else (regular m v F B,0)
  | .dual =>
    if h : finrank K A = 3 then
      let a := aux C P B (.regular h)
      (a.1.map List.reverse,a.2)
    else (none,0)
  | .plus χ =>
    if h : finrank K A = 2 then aux C P B (.plus χ h)
    else (none,0)

variable {D W : ℕ}

def auxOps (d a j D W : ℕ) :=
  (d^4+1) * SweepWork.capOps (a+2) (max 3 (D+1)) (max 3 (j*j*W)) 5

theorem aux_spec (hf : UniformFamily P.V H F A) {B} (hb : B ∈ F)
    (hn : w.Nodup) (ha : w.toFinset = univ) (hw : C.Bounded W) (hd : ∀ i ∈ w, n i ≤ D)
    (t : Three K A) :
    (aux C P B t).1 = Auxiliary.run hf B t ∧
    (aux C P B t).2 ≤ auxOps (Fintype.card I) w.length j D W := by
  obtain ⟨he,hc⟩ := SweepWork.auxiliary C P hf hb t hn ha hw hd
  exact ⟨he,hc.trans (Nat.mul_le_mul_right _ (Nat.add_le_add_right
    (Nat.pow_le_pow_left (card_le_univ B) _) _))⟩

theorem read_spec
    {P : Pivot C.eval (outer C.eval L R S) Sᶜ (cutRank C.eval S)}
    {A : Subalgebra K (Matrix (Fin (cutRank C.eval S)) (Fin (cutRank C.eval S)) K)}
    (hf : UniformFamily P.V (family C.eval L R S) F A)
    (hbound : finrank K A ≤ 3) (hv : finrank K A = 2 → Lookup C.eval m v F) {B} (hb : B ∈ F)
    (hn : w.Nodup) (ha : w.toFinset = univ) (hw : C.Bounded W) (hd : ∀ i ∈ w, n i ≤ D)
    (t : Kind K A) :
    (read C P m v F B t).1 = request hf m B t ∧
    (read C P m v F B t).2 ≤ auxOps (Fintype.card I) w.length (cutRank C.eval S) D W := by
  have h := aux_spec C P hf hb hn ha hw hd
  cases t with
  | regular =>
    rw [read,request]
    split
    next h3 => exact h (.regular h3)
    next h3 =>
      constructor
      · rw [regular]
        split
        next hx =>
          by_cases h2 : finrank K A = 2
          · simp only [orient,hv h2 B hb,Interval.ask]
          · exact False.elim (by have := hf.lower; omega)
        rfl
      · exact Nat.zero_le _
  | dual =>
    rw [read,request]
    split
    next h3 =>
      obtain ⟨he,hc⟩ := h (.regular h3)
      exact ⟨congrArg (Option.map List.reverse) he,hc⟩
    exact ⟨rfl,Nat.zero_le _⟩
  | plus χ =>
    rw [read,request]
    split
    next h2 => exact h (.plus χ h2)
    exact ⟨rfl,Nat.zero_le _⟩

end TTOrder.Prepare
