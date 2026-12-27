module

public import TTOrder.Upper.Auxiliary.Realize
public import TTOrder.Upper.Auxiliary.Path

/-! Solve the size-three tests by a high interval on the auxiliary
tensor. The bound counts rank queries, including those on failure.
The dual order uses the very same search in reverse. -/

@[expose] public section
namespace TTOrder.Auxiliary

open Module Product Selection

variable {I K : Type} [Fintype I] [DecidableEq I] [Field K]
  {n : I → ℕ} {T : Tensor K n} {C D : Finset I} {k : ℕ}
  {p : Pivot T C D k} {H F : Finset (Finset I)}
  {A : Subalgebra K (Matrix (Fin k) (Fin k) K)}
  (hf : UniformFamily p.V H F A) (B : Finset I)

noncomputable def run (t : Three K A) : Option (List I) := search (value hf B t) B

noncomputable def tests (t : Three K A) : ℕ :=
  (query B).tests (cutRank (tensor (value hf B t)))

theorem solve_three (t : Three K A) :
    (∀ w, run hf B t = some w → Internal hf B t.kind w) ∧
    (run hf B t = none ↔ ¬ Viable hf B t.kind) ∧
    tests hf B t ≤ B.card ^ 4 + 1 := by
  let : CommRing A := hf.commRing
  obtain ⟨hs,hn,hc⟩ := solve (value hf B t) B (Selection.test hf B t.kind)
    (value_one hf B t) (cut_test hf B t)
  have he : Viable hf B t.kind ↔ Reach (Selection.test hf B t.kind) 4 ∅ B :=
    ⟨fun h => h.2,fun h => ⟨t.legal,h⟩⟩
  exact ⟨hs,hn.trans he.not.symm,hc⟩

theorem reconstruct (t : Three K A) :
    Viable hf B t.kind ↔ ∃ w, run hf B t = some w ∧ Internal hf B t.kind w := by
  constructor
  · intro hv
    obtain ⟨w,hw⟩ := Option.isSome_iff_exists.mp (Option.isSome_iff_ne_none.mpr
      (fun h => (solve_three hf B t).2.1.mp h hv))
    exact ⟨w,hw,(solve_three hf B t).1 _ hw⟩
  rintro ⟨w,_,hw⟩
  let : CommRing A := hf.commRing
  exact ⟨t.legal,w,hw⟩

theorem solve_regular (h₃ : finrank K A = 3) :
    (∀ w, run hf B (.regular h₃) = some w → Internal hf B .regular w) ∧
    (run hf B (.regular h₃) = none ↔ ¬ Viable hf B .regular) ∧
    tests hf B (.regular h₃) ≤ B.card ^ 4 + 1 :=
  solve_three hf B (.regular h₃)

theorem solve_plus (χ : A →ₐ[K] K) (h₂ : finrank K A = 2) :
    (∀ w, run hf B (.plus χ h₂) = some w → Internal hf B (.plus χ) w) ∧
    (run hf B (.plus χ h₂) = none ↔ ¬ Viable hf B (.plus χ)) ∧
    tests hf B (.plus χ h₂) ≤ B.card ^ 4 + 1 :=
  solve_three hf B (.plus χ h₂)

noncomputable def dualRun (h₃ : finrank K A = 3) : Option (List I) :=
  (run hf B (.regular h₃)).map List.reverse

theorem solve_dual (h₃ : finrank K A = 3)
    (hd : letI : CommRing A := hf.commRing; Legal (Kind.dual (K := K) (A := A))) :
    (∀ w, dualRun hf B h₃ = some w → Internal hf B .dual w) ∧
    (dualRun hf B h₃ = none ↔ ¬ Viable hf B .dual) ∧
    tests hf B (.regular h₃) ≤ B.card ^ 4 + 1 := by
  obtain ⟨hs,hn,hc⟩ := solve_regular hf B h₃
  refine ⟨?_,?_,hc⟩
  · intro w hw
    obtain ⟨u,hu,rfl⟩ := Option.map_eq_some_iff.mp hw
    exact (reverse_regular hf B u).mpr (hs u hu)
  have he : Viable hf B .dual ↔ Viable hf B .regular := by
    constructor
    · rintro ⟨_,w,hw⟩
      exact ⟨trivial,w.reverse,(reverse_regular hf B _).mp (by simpa using hw)⟩
    rintro ⟨_,w,hw⟩
    exact ⟨hd,w.reverse,(reverse_regular hf B w).mpr hw⟩
  exact Option.map_eq_none_iff.trans (hn.trans he.not.symm)

end TTOrder.Auxiliary
