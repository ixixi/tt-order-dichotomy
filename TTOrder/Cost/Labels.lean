module

public import TTOrder.TT

/-! The padding embedding keeps an old tuple or repeats one new label. -/

@[expose] public section
namespace TTOrder

variable {I K : Type} {n : I → ℕ} {t : ℕ}

def padIndex (n : I → ℕ) (t : ℕ) : Coord n ⊕ Fin t → Coord (fun i => n i + t)
  | .inl x => fun i => finSumFinEquiv (.inl (x i))
  | .inr j => fun _ => finSumFinEquiv (.inr j)

theorem padIndex_injective [Nonempty I] (n : I → ℕ) (t : ℕ) :
    Function.Injective (padIndex n t) := by
  obtain ⟨i⟩ := ‹Nonempty I›
  rintro (x|x) (y|y) h
  · congr 1
    exact funext fun j => Sum.inl.inj (finSumFinEquiv.injective (congrFun h j))
  · exact (Sum.inl_ne_inr (finSumFinEquiv.injective (congrFun h i))).elim
  · exact (Sum.inr_ne_inl (finSumFinEquiv.injective (congrFun h i))).elim
  · exact congrArg Sum.inr (Sum.inr.inj (finSumFinEquiv.injective (congrFun h i)))

variable [Field K]

noncomputable def pad (T : Tensor K n) (t : ℕ) : Tensor K (fun i => n i + t) :=
  Function.extend (padIndex n t) (Sum.elim T (fun _ => 1)) (fun _ => 0)

theorem pad_apply [Nonempty I] (T : Tensor K n) (t : ℕ) (u : Coord n ⊕ Fin t) :
    pad T t (padIndex n t u) = Sum.elim T (fun _ => 1) u :=
  (padIndex_injective n t).extend_apply _ _ u

theorem pad_other (T : Tensor K n) {x : Coord (fun i => n i + t)}
    (h : x ∉ Set.range (padIndex n t)) : pad T t x = 0 := by
  unfold pad Function.extend
  exact dite_eq_right (show ¬ ∃ a, padIndex n t a = x from h)

end TTOrder
