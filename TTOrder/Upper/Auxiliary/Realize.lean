module

public import TTOrder.Upper.Auxiliary.Endpoints
public import TTOrder.Upper.Auxiliary.Models

/-! Construct the auxiliary tensor from the selected pivot coefficient.
Its cut for Q is the selected type test, with the two artificial endpoints
on opposite sides and the physical axes in Q on the left. -/

@[expose] public section
namespace TTOrder.Auxiliary

open Product Product.Placement Selection

variable {I K : Type} [Fintype I] [DecidableEq I] [Field K]
  {n : I → ℕ} {T : Tensor K n} {C D : Finset I} {k : ℕ}
  {p : Pivot T C D k} {H F : Finset (Finset I)}
  {A : Subalgebra K (Matrix (Fin k) (Fin k) K)}
  (hf : UniformFamily p.V H F A)

noncomputable def value (B : Finset I) (t : Three K A) (x : Labels n) : Mat K :=
  t.matrix (block hf B ∅ x x)

theorem value_selected {B : Finset I} (hb : B ∈ F) (t : Three K A) (x : Labels n) :
    value hf B t x = t.matrix ⟨p.factor B (rest p x),hf.contains _ hb (p.factor_mem _ _)⟩ := by
  unfold value
  congr 1
  apply Subtype.ext
  rw [block_val hf hb,splice_self]

theorem value_one (B : Finset I) (t : Three K A) : value hf B t (fun _ => none) = 1 := by
  rw [value,block_base,Three.matrix_one]

theorem block_mix (B Q : Finset I) (x y : Labels n) :
    block hf B ∅ (mix Q x y) (mix Q x y) = block hf B Q x y := by
  have e : rest p (mix Q x y) = splice Q (rest p x) (rest p y) := by
    funext i
    by_cases hi : i ∈ Q <;> simp [rest,mix,splice,hi]
  by_cases hb : B ∈ F
  · apply Subtype.ext
    rw [block_val hf hb,block_val hf hb,splice_self,e]
  simp [block,hb]

theorem value_mix (B Q : Finset I) (t : Three K A) (x y : Labels n) :
    value hf B t (mix Q x y) = t.matrix (block hf B Q x y) :=
  congrArg t.matrix (block_mix hf B Q x y)

theorem cut_test (B : Finset I) (t : Three K A) (Q : Finset I) :
    cutRank (tensor (value hf B t)) (cut Q) = Selection.test hf B t.kind Q := by
  let : CommRing A := hf.commRing
  rw [tensor_rank]
  simp only [value_mix]
  exact Three.matrix_rank t (block hf B Q)

theorem selected_endpoints (B : Finset I) (t : Three K A) :
    let U := tensor (value hf B t)
    cutRank U start = 3 ∧ cutRank U stop = 3 ∧
      partialRank U start stop = 3 ∧ partialRank U start (cut B)ᶜ = 3 := by
  obtain ⟨hl,hr,hp⟩ := endpoints (value_one hf B t)
  exact ⟨hl,hr,hp,partial_eq (value_one hf B t) B⟩

/-- All axes outside the tested block may be held on the right. In
particular the target of the search itself has rank three. -/
theorem target_rank (B : Finset I) (t : Three K A) :
    cutRank (tensor (value hf B t)) (cut B) = 3 := by
  have e : cut (Finset.univ : Finset I) = stopᶜ := by
    ext i
    rcases i with _ | (_ | i) <;> simp [cut,stop,axis]
  have h := test_inter hf B Finset.univ t.kind
  rw [Finset.inter_univ] at h
  rw [cut_test,h,← cut_test hf B t,e,cutRank_compl]
  exact (selected_endpoints hf B t).2.1

end TTOrder.Auxiliary
