module

public import TTOrder.Cost.RawBasis.Correct

/-! Recover the cut inequality from the guarded list computation, for
every list of axis indices. Out-of-range indices have no effect. -/

@[expose] public section
namespace TTOrder.RawBasis

open Local Oracle Fixed Encoding
variable {K I : Type} [Field K] [DecidableEq I] {n : I → ℕ}
  {w : List I} {p j d N : ℕ} {P : K → Prop} {guard : Rows K → Rows K}

theorem score (j : ℕ) (v : List K) : signSum j v = readout K j (state j 1 v) := by
  rw [signSum,perms,← List.sum_toFinset _ (Finset.nodup_toList _),Finset.toList_toFinset]
  apply Finset.sum_congr rfl
  intro s _
  change _ = _ * read 1 v (s,key (fun _ : Fin j => (0 : Fin 1)))
  rw [key_one]

omit [Field K] in
theorem track_length (S : Finset I) (C : Train K n w p) : (track S C).length = w.length := by
  induction C <;> simp_all [track]

omit [Field K] in
theorem track_at (S : Finset I) (C : Train K n w p) (i : ℕ) (hi : i < w.length) :
    (track S C).getD i default = ((Flat.data C).getD i default,decide (w[i] ∈ S)) := by
  induction C generalizing i with
  | nil => simp at hi
  | cons G C ih =>
    cases i with
    | zero => rfl
    | succ i => exact ih i (Nat.lt_of_succ_lt_succ hi)

def side (d : ℕ) (s : List ℕ) := Finset.univ.filter fun i : Fin d => i.val ∈ s

omit [Field K] in
theorem tiles_eq {m : Fin d → ℕ} (C : Train K m (List.finRange d) p) (s : List ℕ) :
    tiles (Flat.data C) s = track (side d s) C := by
  unfold tiles
  apply List.ext_getElem
  · simp [Flat.length,track_length]
  intro i hi hj
  have h : i < (List.finRange d).length := by rwa [track_length] at hj
  have he := track_at (side d s) C i h
  rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hj,Option.getD_some] at he
  rw [he,List.getElem_map,List.getElem_range]
  simp [side]

theorem side_map (w : List (Fin d)) : side d (w.map Fin.val) = w.toFinset := by
  ext i
  simp [side,Fin.val_inj]

variable [DecidableEq K]

theorem passes_iff (X : Input K) (s : List ℕ) (b : ℕ)
    (hs : Throughout P (side X.d s) (b+1) X.train)
    (hw : ∀ t ≤ (List.finRange X.d).length, X.train.bond t ≤ N)
    (hg : Preserves P (b+1) N guard) :
    passes (b+1) guard (Flat.data X.train) s = true ↔ cutRank X.eval (side X.d s) ≤ b := by
  have h := generates _ X.train (List.nodup_finRange _) (fun i _ => ⟨0,X.positive i⟩) hs hw hg
  rw [passes,tiles_eq,List.all_eq_true,cutRank_le_iff]
  simp only [decide_eq_true_eq,score]
  constructor
  · intro hz u
    rw [Input.eval,← point_readout]
    exact h.detects _ hz u
  · intro hall v hv
    obtain ⟨u,e⟩ := h.actual _ hv
    rw [e,point_readout]
    exact hall u

end TTOrder.RawBasis
