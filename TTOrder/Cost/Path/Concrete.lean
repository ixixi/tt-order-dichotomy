module

public import TTOrder.Cost.Path.Traverse
public import TTOrder.Cost.Path.Emit
public import TTOrder.Cost.ClockBits

/-! The concrete constant-width train and its actual bit-string
encoding. Packing is tested on the tensor represented by the emitted
cores, including the extra paths for every positive shift. -/

@[expose] public section
namespace TTOrder.Path

def inside (I : Instance) : Word I :=
  [(.inr (false,1),l2),(.inr (false,2),l3)] ++
    (middle I ++ [(.inr (true,0),r1),(.inr (true,1),r2)])

def concrete (K : Type) [Field K] (I : Instance) :=
  emit K (.inr (false,0)) l1 (inside I) (.inr (true,2)) r3

theorem all_inside (I : Instance) :
    allSteps I = (.inr (false,0),l1) :: (inside I ++ [(.inr (true,2),r3)]) := by
  simp [allSteps,left,inside,right]

theorem concrete_axes (I : Instance) :
    (.inr (false,0) : Axis I) :: (axes (inside I) ++ [.inr (true,2)]) = inputOrder I := by
  rw [← all_axes,all_inside]
  simp [axes]

variable {I : Instance}

theorem inside_length (h : Valid3P I) :
    (inside I).length = 6*I.m*I.B + 56*I.m + 2 := by
  have e := ClockBits.axis_count h
  rw [← concrete_axes] at e
  simp only [axes,List.length_cons,List.length_append,List.length_nil,List.length_map] at e
  omega

theorem concrete_eval (K : Type) [Field K] (h : Valid3P I) :
    (concrete K I).eval = gadget K I := by
  funext x
  rw [concrete,emit_eval,← all_inside]
  exact if_congr (all_iff h x) rfl rfl

theorem concrete_padded (K : Type) [Field K] (I : Instance) (t : ℕ) :
    let C := (concrete K I).pad t
    C.Deterministic ∧ C.Bounded (6+t) ∧
      ∀ j, C.bond j = if 0 < j ∧ j < (inputOrder I).length then 6+t else 1 := by
  have hl : (inputOrder I).length = (inside I).length+2 := by
    rw [← concrete_axes]
    simp [axes]
  rw [hl]
  exact emit_padded K _ _ _ _ _ t

theorem concrete_pad_eval (K : Type) [Field K] (h : Valid3P I) (t : ℕ) :
    ((concrete K I).pad t).eval = pad (gadget K I) t := by
  rw [Train.eval_pad _ _ (List.cons_ne_nil _ _) (by
    rw [concrete_axes]
    exact (inputOrder_fits K h).2.1),concrete_eval K h]

variable {K : Type} [Field K] {c : Encoding.Code K}

theorem concrete_accepts (r : Encoding.Reader c) (h : Valid3P I) (t : ℕ) :
    Encoding.Accepts r (5+t) (Encoding.encode c ((concrete K I).pad t)) ↔
      ∃ f, Packing I f := by
  have hw := inputOrder_fits K h
  have hd := (concrete_padded K I t).2.1
  rw [Encoding.accepts_encode r _ (List.cons_ne_nil _ _)
    (by rw [concrete_axes]; exact hw.1)
    (by rw [concrete_axes]; exact hw.2.1)
    (fun _ => Nat.add_pos_left (by decide : 0 < 2) _) (fun j hj => (hd j hj).1),
    concrete_pad_eval K h t]
  exact padded_reduction K h t

theorem encode_concrete (c : Encoding.Code K) (t : ℕ) (I : Instance) :
    Encoding.encode c ((concrete K I).pad t) =
      Encoding.natCode ((inside I).length+2) ++
      (List.replicate ((inside I).length+2) (Encoding.natCode (2+t))).flatten ++
      (List.replicate ((inside I).length+1) (Encoding.natCode (6+t))).flatten ++
      firstBits c t l1 ++ (inside I).flatMap (fun z => bodyBits c t z.2) ++ lastBits c t r3 :=
  encode_emit c t _ _ _ _ _

open scoped Classical in
/-- The finite-state representation has the same gap and the same
optimal order across all fields as the tensor in the reduction. -/
theorem concrete_gap (h : Valid3P I) (t : ℕ) :
    ∃ w : List (Axis I), ∀ (E : Type) [Field E],
      let C := (concrete E I).pad t
      let b := if ∃ f, Packing I f then 5+t else 6+t
      C.Deterministic ∧ C.Bounded (6+t) ∧ C.bond 14 = 6+t ∧
      Fits C.eval (6+t) (inputOrder I) ∧
      cutRank C.eval ((inputOrder I).take 14).toFinset = 6+t ∧
      Fits C.eval b w ∧ Optimum C.eval b := by
  obtain ⟨w,hw⟩ := uniform_gap h t
  refine ⟨w,fun E _ => ?_⟩
  obtain ⟨hd,hb,hj⟩ := concrete_padded E I t
  obtain ⟨_,_,hf,hr,_⟩ := inputTT_pad_gap E h t
  have h₁₄ := (inputOrder_fourteen E h).1
  refine ⟨hd,hb,(hj 14).trans (ite_eq_left ⟨by decide,h₁₄⟩),?_⟩
  rw [concrete_pad_eval E h t,← inputTT_pad_eval E h t]
  exact ⟨hf,hr,hw E⟩

theorem concrete_size (c : Encoding.Code K) (I : Instance) (t : ℕ) :
    let u := Encoding.encode c ((concrete K I).pad t)
    let d := (inputOrder I).length
    d ≤ u.length ∧ u.length ≤ d * ClockBits.budget c t + 3 := by
  obtain ⟨hd,hb,_⟩ := concrete_padded K I t
  have hl := Encoding.shape ((concrete K I).pad t)
    (fun _ _ => Nat.add_pos_left (by decide : 0 < 2) _) (fun _ hi => (hb _ hi).1)
  have hu := Encoding.deterministic_length_le c _ (D := 2+t) (fun _ _ => le_rfl) hb hd
  rw [congrArg List.length (concrete_axes I)] at hu
  refine ⟨?_,hu⟩
  exact (congrArg List.length (concrete_axes I)).symm.trans_le
    (hl.1.trans (Encoding.entries_le_bits c _))

/-- Validity and the linear size bound also cover malformed unary strings. -/
theorem concrete_unary (r : Encoding.Reader c) (s : Encoding.Bits) (t : ℕ) :
    let u := Encoding.encode c ((concrete K (Unary.total s).val).pad t)
    u.length ≤ max (13*s.length) 296 * ClockBits.budget c t + 3 ∧
    (Encoding.Accepts r (5+t) u ↔ ∃ J, Valid3P J ∧ Unary.encode J = s ∧ ∃ f, Packing J f) := by
  have h := (Unary.total s).property
  exact ⟨(concrete_size c _ t).2.trans (Nat.add_le_add_right
    (Nat.mul_le_mul_right _ (ClockBits.axis_count_total s)) _),
    (concrete_accepts r h t).trans (valid_packing s)⟩

end TTOrder.Path
