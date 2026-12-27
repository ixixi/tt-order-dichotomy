module

public import TTOrder.Cost.Fixed.Codec.Words

/-! Evaluation, internal widths and serialization of the train for
a nontrivial tape. The letters at the two boundaries contribute
respectively one incoming state and one outgoing state. -/

@[expose] public section
namespace TTOrder.Fixed.Codec

variable {I : Type} (K : Type) [Field K] {D W : ℕ} [NeZero W]

def tail (b : I) (g : Letter D W) :
    (v : Tape I D W) → Train K (fun _ : I => D) (axes v ++ [b]) W
  | [] => .cons (last K g) .nil
  | (i,f) :: v => .cons (i := i) (body K f) (tail b g v)

def make (a : I) (f : Letter D W) (v : Tape I D W) (b : I) (g : Letter D W) :
    Train K (fun _ : I => D) (a :: (axes v ++ [b])) 1 :=
  .cons (first K f) (tail K b g v)

omit [NeZero W] in
theorem row {p q : ℕ} (r : Fin p → Fin W) (s : Fin q → Fin W) (hs : Function.Injective s)
    (f : Letter D W) (x : Fin D) (i : Fin p) : Train.PartialRow (layer K r s f x i) := by
  constructor
  · intro j
    simp only [layer,Matrix.of_apply]
    split <;> simp
  · intro j k hj hk
    simp [layer] at hj hk
    exact hs (Option.some.inj (hj.symm.trans hk))

theorem tail_deterministic (b : I) (g : Letter D W) (v : Tape I D W) :
    (tail K b g v).Deterministic := by
  induction v with
  | nil =>
    exact ⟨fun x i => row K _ _ (fun _ _ _ => Subsingleton.elim ..) g x i,trivial⟩
  | cons a v ih =>
    obtain ⟨i,f⟩ := a
    exact ⟨fun x j => row K _ _ Function.injective_id f x j,ih⟩

theorem deterministic (a : I) (f : Letter D W) (v : Tape I D W) (b : I) (g : Letter D W) :
    (make K a f v b g).Deterministic :=
  ⟨fun x i => row K _ _ Function.injective_id f x i,tail_deterministic K b g v⟩

theorem tail_bond (b : I) (g : Letter D W) (v : Tape I D W) (j : ℕ) :
    (tail K b g v).bond j = if j ≤ v.length then W else 1 := by
  induction v generalizing j with
  | nil => rcases j with _|(_|j) <;> simp [tail,Train.bond]
  | cons a v ih =>
    obtain ⟨i,f⟩ := a
    cases j with
    | zero => simp [tail,Train.bond]
    | succ j => exact (ih j).trans (by simp)

theorem bond (a : I) (f : Letter D W) (v : Tape I D W) (b : I) (g : Letter D W)
    (j : ℕ) :
    (make K a f v b g).bond j = if 0 < j ∧ j < v.length+2 then W else 1 := by
  cases j with
  | zero => simp [Train.bond]
  | succ j =>
    rw [make,Train.bond,tail_bond]
    split_ifs <;> omega

omit [NeZero W] in
theorem step {p : ℕ} (r : Fin p → Fin W) (f : Letter D W) (i : I)
    {v : List I} (C : Train K (fun _ => D) v W) (x : I → Fin D) (j : Fin p) :
    (Train.cons (i := i) (layer K r id f) C).run x j 0 =
      (f (x i) (r j)).elim 0 (fun s => C.run x s 0) := by
  rw [Train.run,Matrix.mul_apply]
  cases he : f (x i) (r j) with
  | none => simp [layer,he]
  | some s => simp [layer,he,ite_mul]

omit [Field K] [NeZero W] in
theorem run_none (u : Tape I D W) (x : I → Fin D) : run u x none = none := by
  induction u with
  | nil => rfl
  | cons _ _ h => exact h

theorem tail_eval (b : I) (g : Letter D W) (v : Tape I D W) (x : I → Fin D) (j : Fin W) :
    (tail K b g v).run x j 0 =
      if run (v ++ [(b,g)]) x (some j) = some 0 then 1 else 0 := by
  induction v generalizing j with
  | nil =>
    erw [tail,Train.run,Train.run,Matrix.mul_one]
    simp [last,layer,run]
  | cons a v ih =>
    obtain ⟨i,f⟩ := a
    erw [tail,body,step,List.cons_append]
    change _ = if run (v ++ [(b,g)]) x (f (x i) j) = some 0 then 1 else 0
    simp only [id_eq]
    cases he : f (x i) j with
    | none => simp [run_none]
    | some y => exact ih y

theorem eval (a : I) (f : Letter D W) (v : Tape I D W) (b : I) (g : Letter D W) :
    (make K a f v b g).eval = tensor K ((a,f) :: (v ++ [(b,g)])) := by
  funext x
  erw [Train.eval,make,first,step]
  change _ = if run (v ++ [(b,g)]) x (f (x a) 0) = some 0 then 1 else 0
  cases he : f (x a) 0 with
  | none => simp [run_none]
  | some y => exact tail_eval K b g v x y

variable {K : Type} [Field K] (c : Encoding.Code K)

theorem tail_bytes (b : I) (g : Letter D W) (v : Tape I D W) :
    (Encoding.coefficients (tail K b g v)).flatMap c.put =
      (v.map Prod.snd).flatMap (bodyBits c) ++ lastBits c g := by
  induction v with
  | nil => simp [tail,Encoding.coefficients,lastBits]
  | cons a v ih =>
    obtain ⟨i,f⟩ := a
    erw [tail,Encoding.coefficients,List.flatMap_append,ih,List.map_cons,
      List.flatMap_cons,List.append_assoc]
    rfl

theorem encode (a : I) (f : Letter D W) (v : Tape I D W) (b : I) (g : Letter D W) :
    Encoding.encode c (make K a f v b g) = pack c (f :: (v.map Prod.snd ++ [g])) := by
  rw [pack_split,Encoding.encode,header _ (W := W) (by
    intro j hj h
    rw [bond,ite_eq_left ⟨hj,by simp [axes] at h; omega⟩])]
  rw [make,Encoding.coefficients,List.flatMap_append,tail_bytes]
  simp only [firstBits,List.append_assoc,List.length_cons,List.length_append,List.length_nil,
    axes,List.length_map]

end TTOrder.Fixed.Codec
