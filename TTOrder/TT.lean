module

public import TTOrder.Train

/-! Exact reconstruction from ranks. All intermediate row bases are chosen
from actual partial assignments. This is an existence proof over a field. -/

@[expose] public section
namespace TTOrder

variable {I K : Type} {n : I → ℕ} [DecidableEq I] {J : Finset I} {w : List I}

def fill (J : Finset I) (a : Cells n J) (x : Coord n) : Coord n :=
  fun i => if h : i ∈ J then a ⟨i, h⟩ else x i

def addCell (i : I) (a : Cells n J) (v : Fin (n i)) : Cells n (insert i J) :=
  fun j => if h : j.val ∈ J then a ⟨j, h⟩ else
    Fin.cast (congrArg n ((Finset.mem_insert.mp j.property).resolve_right h).symm) v

theorem fill_addCell (i : I) (a : Cells n J) (x : Coord n) :
    fill (insert i J) (addCell i a (x i)) x = fill J a x := by
  funext j
  by_cases h : j ∈ J
  · simp [fill, addCell, h]
  by_cases hj : j = i
  · subst j; simp [fill, addCell, h]
  simp [fill, h, hj]

variable [Field K] [Fintype I] {T : Tensor K n}

/-- A nonzero entry witnesses positive rank at every cut. -/
theorem cutRank_pos (h : T ≠ 0) (S : Finset I) : 0 < cutRank T S := by
  obtain ⟨x, hx⟩ := Function.ne_iff.mp h
  let e := joinCells n S
  let a : Fin 1 → Cells n S := fun _ => (e.symm x).1
  let b : Fin 1 → OtherCells n S := fun _ => (e.symm x).2
  have hd : ((flatten T S).submatrix a b).det ≠ 0 := by
    rw [Matrix.det_fin_one]
    change T (e (e.symm x)) ≠ 0
    rw [e.apply_symm_apply]
    exact hx
  have := (flatten T S).rank_submatrix_le a b
  rw [Matrix.rank_of_det_ne_zero hd, Fintype.card_fin] at this
  exact this

/-- The coordinates of any row in a basis of actual rows work simultaneously
for every assignment of the unread axes. -/
theorem row_expansion (T : Tensor K n) (S : Finset I) :
    ∃ (a : Fin (cutRank T S) → Cells n S)
      (c : Cells n S → Fin (cutRank T S) → K), Function.Injective a ∧
      LinearIndependent K ((flatten T S).row ∘ a) ∧
      ∀ l x, ∑ j, c l j * T (fill S (a j) x) = T (fill S l x) := by
  let A := flatten T S
  obtain ⟨a, ha, hs, hi⟩ := row_basis A
  have hex (l : Cells n S) : ∃ c : Fin A.rank → K, ∑ j, c j • A.row (a j) = A.row l := by
    apply (Submodule.mem_span_range_iff_exists_fun K (v := A.row ∘ a)).mp
    rw [hs]
    exact Submodule.subset_span ⟨l, rfl⟩
  choose c hc using hex
  refine ⟨a, c, ha, hi, ?_⟩
  intro l x
  have he := congrFun (hc l) (fun i => x i)
  rw [Finset.sum_apply] at he
  exact he

private theorem reconstruct_rows {p : ℕ} (h : T ≠ 0) (a : Fin p → Cells n J)
    (hn : w.Nodup) (hw : w ≠ []) (hs : J ∪ w.toFinset = Finset.univ)
    (hd : ∀ i ∈ w, i ∉ J) :
    ∃ C : Train K n w p, (∀ x j, C.run x j 0 = T (fill J (a j) x)) ∧
      ∀ t, 0 < t → t ≤ w.length → C.bond t = cutRank T (cutAt J w t) := by
  classical
  induction w generalizing J p with
  | nil => contradiction
  | cons i w ih =>
    have hi := hd i List.mem_cons_self
    have hu : insert i J ∪ w.toFinset = Finset.univ := by
      simpa [Finset.insert_union, Finset.union_insert] using hs
    have hn' := List.nodup_cons.mp hn
    by_cases he : w = []
    · subst w
      simp only [List.toFinset_nil, Finset.union_empty] at hu
      obtain ⟨z, _⟩ := Function.ne_iff.mp h
      let G : Fin (n i) → Matrix (Fin p) (Fin 1) K := fun v => Matrix.of fun j _ =>
        T (fill (insert i J) (addCell i (a j) v) z)
      refine ⟨Train.cons G .nil, ?_, ?_⟩
      · intro x j
        rw [Train.run, Train.run, Matrix.mul_one]
        change T (fill _ _ _) = _
        rw [← fill_addCell i (a j) x]
        congr 1
        funext k
        have hk : k ∈ insert i J := hu.symm ▸ Finset.mem_univ k
        simp only [fill, dite_eq_left hk]
      · intro t ht hlen
        have ht1 : t = 1 := by simp at hlen; omega
        subst t
        have hu' : cutAt J [i] 1 = Finset.univ := by simpa [cutAt] using hu
        rw [hu']
        exact le_antisymm (cutRank_pos h _) (cutRank_univ_le_one T)
    obtain ⟨a', c, _, _, hc⟩ := row_expansion T (insert i J)
    have hd' : ∀ j ∈ w, j ∉ insert i J := by
      intro j hj
      exact fun hji => (Finset.mem_insert.mp hji).elim
        (fun e => hn'.1 (e ▸ hj)) (hd j (List.mem_cons_of_mem _ hj))
    obtain ⟨C, hC, hb⟩ := ih a' hn'.2 he hu hd'
    let G : Fin (n i) → Matrix (Fin p) (Fin (cutRank T (insert i J))) K :=
      fun v => Matrix.of fun j k => c (addCell i (a j) v) k
    refine ⟨Train.cons G C, ?_, ?_⟩
    · intro x j
      rw [Train.run, Matrix.mul_apply]
      simp only [hC, G, Matrix.of_apply, hc, fill_addCell]
    · rintro (_ | t) ht hlen
      · omega
      have eq : cutAt J (i :: w) (t+1) = cutAt (insert i J) w t := by
        simp [cutAt, Finset.insert_union, Finset.union_insert]
      rw [eq, Train.bond]
      cases t with
      | zero => simp [Train.bond, cutAt]
      | succ t => exact hb _ (Nat.succ_pos _) (Nat.succ_le_succ_iff.mp hlen)

/-- A nonzero tensor has one train realizing *all* prefix ranks at once. -/
theorem exact_bonds (h : T ≠ 0) (hn : w.Nodup) (hw : w ≠ [])
    (hs : w.toFinset = Finset.univ) :
    ∃ C : Train K n w 1, C.eval = T ∧
      ∀ t ≤ w.length, C.bond t = cutRank T (w.take t).toFinset := by
  let a : Fin 1 → Cells n ∅ := fun _ i => (Finset.notMem_empty _ i.property).elim
  obtain ⟨C, he, hb⟩ := reconstruct_rows h a hn hw (by simp [hs]) (by simp)
  refine ⟨C, ?_, ?_⟩
  · funext x
    change C.run x 0 0 = _
    rw [he]
    congr 1
  · intro t ht
    rcases Nat.eq_zero_or_pos t with rfl | hp
    · simp only [Train.bond, List.take_zero, List.toFinset_nil]
      exact le_antisymm (cutRank_pos h _) (cutRank_empty_le_one T)
    simpa [cutAt] using hb t hp ht

namespace Train

/-- All cores are zero matrices of size one. -/
def zeros : (w : List I) → Train K n w 1
  | [] => .nil
  | _ :: v => .cons (fun _ => 0) (zeros v)

omit [DecidableEq I] [Fintype I] in
theorem zeros_bond (w : List I) (t : ℕ) : (zeros (K := K) (n := n) w).bond t = 1 := by
  induction w generalizing t with
  | nil => cases t <;> rfl
  | cons i w ih =>
    cases t with
    | zero => rfl
    | succ t => exact ih t

omit [DecidableEq I] [Fintype I] in
theorem zeros_eval (hw : w ≠ []) : (zeros (K := K) (n := n) w).eval = 0 := by
  cases w with
  | nil => contradiction
  | cons i v => funext x; simp [eval, zeros, run]

def Bounded (C : Train K n w 1) (b : ℕ) : Prop :=
  ∀ t ≤ w.length, 0 < C.bond t ∧ C.bond t ≤ b

end Train

/-- Algebraic part of verification and reconstruction for positive bounds.
The order is supplied and must list each physical axis once. -/
theorem verify_reconstruct (T : Tensor K n) {b : ℕ} (hb : 1 ≤ b) (hw : w ≠ []) :
    Fits T b w ↔ w.Nodup ∧ w.toFinset = Finset.univ ∧
      ∃ C : Train K n w 1, C.eval = T ∧ C.Bounded b := by
  constructor
  · intro hf
    refine ⟨hf.1, hf.2.1, ?_⟩
    by_cases h : T = 0
    · exact ⟨Train.zeros w, (Train.zeros_eval hw).trans h.symm,
        fun t _ => by rw [Train.zeros_bond]; exact ⟨Nat.zero_lt_one, hb⟩⟩
    obtain ⟨C, he, hr⟩ := exact_bonds h hf.1 hw hf.2.1
    refine ⟨C, he, ?_⟩
    intro t ht
    rw [hr _ ht]
    exact ⟨cutRank_pos h _, by
      simpa [cutAt] using ((walk_univ_iff T hb).mpr hf).2.2.2 t ht⟩
  · rintro ⟨hn, hs, C, rfl, hc⟩
    exact ⟨hn, hs, fun t _ ht => (C.cutRank_le_bond hn t).trans (hc t ht.le).2⟩

end TTOrder
