module

public import TTOrder.Cost.Partial.Sound

/-! The threshold test on two disjoint sets of axis indices.
For a small finite field it is run after one fixed field extension. -/

@[expose] public section
namespace TTOrder.Partial

open Oracle RawBasis Encoding Height
variable {K I : Type} [DecidableEq I] {n : I → ℕ}
  {w : List I} {p d j N : ℕ} {S : Finset K} {P : K → Prop} {guard : Rows K → Rows K}

theorem path_length (L R : Finset I) (C : Train K n w p) : (path L R C).length = w.length := by
  induction C <;> simp_all [path]

theorem path_at (L R : Finset I) (C : Train K n w p) (i : ℕ) (hi : i < w.length) :
    (path L R C).getD i default = ((Flat.data C).getD i default,flags L R w[i]) := by
  induction C generalizing i with
  | nil => simp at hi
  | cons G C ih =>
    cases i with
    | zero => rfl
    | succ i => exact ih i (Nat.lt_of_succ_lt_succ hi)

theorem layers_eq {m : Fin d → ℕ} (C : Train K m (List.finRange d) p) (l r : List ℕ) :
    layers (Flat.data C) l r = path (side d l) (side d r) C := by
  unfold layers
  apply List.ext_getElem
  · simp [Flat.length,path_length]
  intro i hi hj
  have h : i < (List.finRange d).length := by rwa [path_length] at hj
  have he := path_at (side d l) (side d r) C i h
  rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hj,Option.getD_some] at he
  rw [he,List.getElem_map,List.getElem_range]
  simp [flags,side]

theorem trivial_size [Field K] (S : Finset K) (j : ℕ) (L R : Finset I) (C : Train K n w p) :
    FitsSize (fun _ => True) S j L R C := by
  induction C with
  | nil => exact True.intro
  | cons G C ih => exact ⟨ih,fun _ _ _ => True.intro⟩

def Small (j N : ℕ) (a : ℚ) :=
  (rationals.put a).length ≤ 2*rowBits j N N + 2*(N*j) + 11

theorem rational_size (L R : Finset I) (C : Train ℚ n w p)
    (hc : payload (coefficients C) ≤ N) (hd : w.length ≤ N) :
    FitsSize (Small j N) (grid j) j L R C := by
  induction C with
  | nil => exact True.intro
  | @cons i w p q G C ih =>
    rw [FitsSize]
    refine ⟨ih ?_ ((Nat.le_succ _).trans hd),?_⟩
    · rw [coefficients,payload_append] at hc
      exact (Nat.le_add_left _ _).trans hc
    intro u hu x
    have hx := (bundle_entry (.cons G C) u hu x).mono (rowBits_mono hc hd)
    apply hx.word (pow_pos (denom_pos _) _)
    rw [pow_mul]
    exact Nat.pow_le_pow_left ((denom_bound _).trans (Nat.pow_le_pow_right (by decide) hc)) _

theorem check_iff [Field K] [DecidableEq K] {m : Fin d → ℕ}
    (C : Train K m (List.finRange d) 1) (l r : List ℕ) (hd : Disjoint (side d l) (side d r))
    (hm : ∀ i, 0 < m i) (hs : FitsSize P S j (side d l) (side d r) C)
    (hw : ∀ t ≤ (List.finRange d).length, C.bond t ≤ N) (hg : Preserves P j N guard)
    (hc : j < S.card) :
    check S j guard (Flat.data C) l r = true ↔ partialRank C.eval (side d l) (side d r) < j := by
  have h := captures _ _ C (List.nodup_finRange _) hm hs hw hg
  rw [check,layers_eq,List.all_eq_true,← not_le,sweep_threshold C
    (List.nodup_finRange _) (List.toFinset_finRange _) hd hc,sweep_nonzero]
  simp only [decide_eq_true_eq,score]
  constructor
  · rintro hz ⟨u,hu,he⟩
    exact he (h.detects _ hz u hu)
  · intro hz v hv
    obtain ⟨u,he,hu⟩ := h.actual _ hv
    rw [he]
    exact by_contra fun he => hz ⟨u,hu,he⟩
  · exact List.nodup_finRange _

end TTOrder.Partial
