module

public import TTOrder.Cost.ClockBits.Reindex
public import TTOrder.Cost.Deterministic
public import TTOrder.Clock.Gap

/-! Determinism and the optimization problem are invariant under renaming
the supplied train. -/

@[expose] public section
namespace TTOrder.Encoding

variable {I J K : Type} {n : I → ℕ} {m : J → ℕ} [Field K] {c : Code K}

theorem rename_deterministic (e : J → I) (u : List J)
    {p : ℕ} (C : Train K n (u.map e) p) (h : C.Deterministic) :
    (rename e u C).Deterministic := by
  induction u generalizing p with
  | nil => cases C; trivial
  | cons j u ih =>
    cases C with
    | cons G C => exact ⟨h.1,ih C h.2⟩

theorem decode_deterministic (r : Reader c) {w : List I} (C : Train K n w 1)
    (hn : ∀ i, 0 < n i) (hb : ∀ t ≤ w.length, 0 < C.bond t)
    (h : C.Deterministic) {X : Input K} (e : Fin X.d ≃ I)
    (hw : (List.finRange X.d).map e = w) (hx : Input.decode r (encode c C) = some X) :
    X.train.Deterministic := by
  subst w
  have hc (t) (ht : t ≤ X.d) : 0 < (rename e (List.finRange X.d) C).bond t := by
    rw [(rename_data _ _ _).2.2]
    exact hb t (by simpa)
  let Y : Input K :=
    ⟨X.d,n ∘ e,rename e (List.finRange X.d) C,X.nonempty,fun _ => hn _,hc⟩
  have he : Input.write c Y = encode c C := rename_encode c e (List.finRange X.d) C
  have hy : Y = X := Input.write_injective r (he.trans ((Input.decode_iff r).mp hx))
  exact (congrArg (fun Z : Input K => Z.train.Deterministic) hy).mp
    (rename_deterministic e (List.finRange X.d) C h)

variable [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

theorem optimum_reindex (e : J ≃ I) (h : ∀ j, m j = n (e j))
    {U : Tensor K m} {T : Tensor K n} (ht : ∀ x, U (reindex e h x) = T x)
    (b : ℕ) :
    Optimum U b ↔ Optimum T b := by
  simp only [Optimum,hasOrder_reindex e h ht]

end TTOrder.Encoding
