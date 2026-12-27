module

public import TTOrder.Clock.Uniform
public import TTOrder.Cost.ClockBits.Size
public import TTOrder.Cost.ClockBits.Decoded

/-! The supplied train of §8 as a bit string. The input and output use
the parsers from the two sections of the paper. The length estimate
counts all bits, without estimating the time to produce them. -/

@[expose] public section
namespace TTOrder.ClockBits

open Encoding

variable {K : Type} [Field K] {c : Code K} {I : Instance}

/-- Serialize the actual padded train. Invalid input selects the fixed
negative instance, so even that output is a well-formed train. -/
def write (c : Code K) (s : Encoding.Bits) (t : ℕ) : Encoding.Bits :=
  Encoding.encode c ((inputTT K (Unary.total s).property).pad t)

theorem axis_count (h : Valid3P I) :
    (inputOrder I).length = 6*I.m*I.B + 56*I.m + 4 := by
  have hp := inputOrder_fits ℚ h
  have he := List.toFinset_card_of_nodup hp.1
  rw [hp.2.1,Finset.card_univ,card_axis h] at he
  exact he.symm

theorem axis_count_valid (h : Valid3P I) :
    3 * (inputOrder I).length ≤ 37 * (Unary.encode I).length := by
  rw [axis_count h,Unary.length_encode h,Nat.mul_assoc 6]
  have ha : 3*I.m ≤ I.m*I.B := by
    rw [Nat.mul_comm 3]
    exact Nat.mul_le_mul_left _ h.three_le_B
  omega

theorem axis_count_total (s : Encoding.Bits) :
    (inputOrder (Unary.total s).val).length ≤ max (13*s.length) 296 := by
  by_cases h : ∃ J, Valid3P J ∧ Unary.encode J = s
  · obtain ⟨J,hJ,rfl⟩ := h
    rw [Unary.total_encode hJ]
    have := axis_count_valid hJ
    omega
  rw [Unary.total_invalid h,axis_count fixedNo_valid]
  exact le_max_right _ _

/-- The per-axis budget is constant for fixed padding and coefficient code. -/
def budget (c : Code K) (t : ℕ) : ℕ :=
  2*(2+t) + 2*(6+t) + 8 + (2+t)*(6+t)*(6+t)*binarySize c

theorem budget_rational (t : ℕ) :
    budget rationals t = 2*(2+t) + 2*(6+t) + 8 + (2+t)*(6+t)*(6+t)*11 := by
  rw [budget, show binarySize rationals = 11 by decide]

theorem budget_finite [DecidableEq K] (l : List K) (hl : ∀ x, x ∈ l) (t : ℕ) :
    budget (fixed l hl) t =
      2*(2+t) + 2*(6+t) + 8 + (2+t)*(6+t)*(6+t)*l.length := by
  rw [budget,binarySize,fixed_length,fixed_length,max_self]

theorem write_size (c : Code K) (s : Encoding.Bits) (t : ℕ) :
    let d := (inputOrder (Unary.total s).val).length
    d ≤ (write c s t).length ∧ (write c s t).length ≤ d * budget c t + 3 := by
  have h := (Unary.total s).property
  have hb := (inputTT_pad_gap K h t).1
  refine ⟨?_,deterministic_length_le c _ (D := 2+t) (fun _ _ => le_rfl)
    hb (deterministic_input K h t).1⟩
  have hd := shape ((inputTT K h).pad t) (fun _ _ => Nat.add_pos_left (by decide : 0 < 2) _)
    (fun _ hi => (hb _ hi).1)
  exact hd.1.trans (entries_le_bits c _)

/-- On valid instances the encoded size grows linearly in both directions. -/
theorem write_valid (c : Code K) (h : Valid3P I) (t : ℕ) :
    let N := (Unary.encode I).length
    let u := write c (Unary.encode I) t
    3*N ≤ u.length ∧ u.length ≤ 37*N / 3 * budget c t + 3 := by
  obtain ⟨hl,hu⟩ := write_size c (Unary.encode I) t
  rw [Unary.total_encode h] at hl hu
  refine ⟨le_trans ?_ hl,hu.trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ ?_) _)⟩
  · have hm := Nat.le_mul_of_pos_left I.B h.1
    rw [Unary.length_encode h,axis_count h,Nat.mul_assoc 6]
    omega
  · have := axis_count_valid h
    omega

theorem write_bound (c : Code K) (s : Encoding.Bits) (t : ℕ) :
    (write c s t).length ≤ max (13*s.length) 296 * budget c t + 3 := by
  exact (write_size c s t).2.trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ (axis_count_total s)) _)

theorem write_invalid (c : Code K) {s : Encoding.Bits}
    (hs : ¬∃ J, Valid3P J ∧ Unary.encode J = s) (t : ℕ) :
    write c s t = write c (Unary.encode fixedNo) t := by
  have h : Unary.total s = Unary.total (Unary.encode fixedNo) := by
    apply Subtype.ext
    rw [Unary.total_invalid hs, Unary.total_encode fixedNo_valid]
  exact congrArg (fun V : {J : Instance // Valid3P J} =>
    Encoding.encode c ((inputTT K V.property).pad t)) h

theorem decode_write (r : Reader c) (s : Encoding.Bits) (t : ℕ) :
    let J := (Unary.total s).val
    let C := (inputTT K (Unary.total s).property).pad t
    ∃ X : Encoding.Input K, ∃ e : Fin X.d ≃ Axis J,
      ∃ he : ∀ j, X.n j = (fun _ : Axis J => 2+t) (e j),
      (List.finRange X.d).map e = inputOrder J ∧
      Encoding.Input.decode r (write c s t) = some X ∧
      (∀ i, X.train.bond i = C.bond i) ∧
      ∀ x, X.eval (reindex e he x) = C.eval x := by
  have h := (Unary.total s).property
  have hl := (inputOrder_fourteen K h).1
  have hp := inputTT_pad_gap K h t
  exact decode_order r _ (List.ne_nil_iff_length_pos.mpr (by omega))
    hp.2.2.1.1 hp.2.2.1.2.1 (fun _ => Nat.add_pos_left (by decide : 0 < 2) _)
    (fun _ hi => (hp.1 _ hi).1)

theorem accepts_iff (r : Reader c) (s : Encoding.Bits) (t b : ℕ) :
    Accepts r b (write c s t) ↔
      HasOrder ((inputTT K (Unary.total s).property).pad t).eval b := by
  obtain ⟨_,e,h,_,hx,_,ht⟩ := decode_write r s t
  exact (accepts_iff_of_decode r hx b).trans (hasOrder_reindex e h ht b)

/-- Exact equivalence on bit strings at every threshold at least five,
with a linear output bound independent of the packing. -/
theorem unary_bits (r : Reader c) (s : Encoding.Bits) (b : ℕ) (hb : 5 ≤ b) :
    let u := write c s (b-5)
    u.length ≤ max (13*s.length) 296 * budget c (b-5) + 3 ∧
    (∃ X, Encoding.Input.decode r u = some X) ∧
    (Accepts r b u ↔ ∃ J, Valid3P J ∧ Unary.encode J = s ∧ ∃ f, Packing J f) := by
  obtain ⟨X,_,_,_,hx,_⟩ := decode_write r s (b-5)
  exact ⟨write_bound _ _ _,⟨X,hx⟩,(accepts_iff r _ _ _).trans (unary_train_reduction K s b hb)⟩

open scoped Classical in
/-- A single order of the named axes works for every field and every
coefficient reader. On the decoded train its positions are obtained by
the unique renaming that sends the supplied order to the original one. -/
theorem uniform_decoded_gap (s : Encoding.Bits) (t : ℕ) :
    let J := (Unary.total s).val
    let a := if ∃ f, Packing J f then 5+t else 6+t
    ∃ w : List (Axis J), ∀ (F : Type) [Field F] (code : Code F) (r : Reader code),
      ∃ X : Encoding.Input F, ∃ e : Fin X.d ≃ Axis J,
        Encoding.Input.decode r (write code s t) = some X ∧
        (List.finRange X.d).map e = inputOrder J ∧
        (∀ j, X.n j = 2+t) ∧ X.train.Deterministic ∧ X.train.Bounded (6+t) ∧
        14 < X.d ∧ X.train.bond 14 = 6+t ∧
        Fits X.eval (6+t) (List.finRange X.d) ∧
        cutRank X.eval ((List.finRange X.d).take 14).toFinset = 6+t ∧
        Fits X.eval a (w.map e.symm) ∧ Optimum X.eval a := by
  classical
  have h := (Unary.total s).property
  obtain ⟨w,hw⟩ := uniform_gap h t
  refine ⟨w,fun F _ code r => ?_⟩
  obtain ⟨X,e,he,ho,hx,hb,ht⟩ := decode_write r s t
  obtain ⟨hc,h14,hf,hr,_⟩ := inputTT_pad_gap F h t
  have hl := congrArg List.length ho
  rw [List.length_map,List.length_finRange] at hl
  have hd := decode_deterministic r ((inputTT F h).pad t)
    (fun _ => Nat.add_pos_left (by decide : 0 < 2) _) (fun _ hi => (hc _ hi).1)
    (deterministic_input F h t).1 e ho hx
  refine ⟨X,e,hx,ho,he,hd,?_,hl.symm ▸ (inputOrder_fourteen F h).1,
    (hb 14).trans h14,?_,?_,?_,(optimum_reindex e he ht _).mpr (hw F).2⟩
  · intro i hi
    rw [hb]
    exact hc i (by rw [List.length_finRange,hl] at hi; exact hi)
  · rw [fits_reindex e he ht,ho]
    exact hf
  · rw [cutRank_reindex e he ht,← List.toFinset_map,List.map_take,ho]
    exact hr
  · rw [fits_reindex e he ht]
    simpa [List.map_map] using (hw F).1

end TTOrder.ClockBits
