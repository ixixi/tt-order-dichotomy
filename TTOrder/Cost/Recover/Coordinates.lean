module

public import TTOrder.Cost.Recover.Search

/-! A full-rank minor determines coordinates for all candidate rows.
The determinant expressions use only scalar operations and bounded
enumeration, including over a field of positive characteristic. -/

@[expose] public section
namespace TTOrder.Recover
open Finset Matrix SweepWork

variable {K I : Type} [Field K] {r : ℕ}

def detTerm (M : Matrix (Fin r) (Fin r) K) : Term K :=
  Term.sum (enum (Equiv.Perm (Fin r))) fun σ =>
    .mul (.val (↑(↑(Equiv.Perm.sign σ) : ℤ) : K))
      (Term.prod (enum (Fin r)) fun i => .val (M (σ i) i))

theorem det_eval (M : Matrix (Fin r) (Fin r) K) :
    (detTerm M).eval = M.det := by
  rw [detTerm,enum_sum,Matrix.det_apply']
  apply Finset.sum_congr rfl
  intro σ _
  rw [Term.eval,enum_prod]
  rfl

def detOps (r : ℕ) := r.factorial * ((r+1)+1)

theorem det_ops (M : Matrix (Fin r) (Fin r) K) :
    (detTerm M).ops ≤ detOps r := by
  unfold detTerm detOps
  refine (Term.sum_ops _ (c := r+1) ?_).trans ?_
  · intro σ
    simp only [Term.ops,zero_add]
    apply Nat.succ_le_succ
    refine (Term.prod_ops _ (c := 0) (fun _ => le_rfl)).trans ?_
    rw [enum_size,Fintype.card_fin,zero_add,mul_one]
  rw [enum_size,Fintype.card_perm,Fintype.card_fin]

def quotient (M : Matrix (Fin r) (Fin r) K) (x : Fin r → K) (a : Fin r) : Term K :=
  .div (detTerm (M.updateCol a x)) (detTerm M)

def quotientOps (r : ℕ) := detOps r + detOps r + 1

theorem quotient_ops (M : Matrix (Fin r) (Fin r) K) (x : Fin r → K) (a : Fin r) :
    (quotient M x a).ops ≤ quotientOps r :=
  Nat.succ_le_succ (Nat.add_le_add (det_ops _) (det_ops _))

theorem quotient_eq {M : Matrix (Fin r) (Fin r) K} {x c : Fin r → K}
    (hm : M.det ≠ 0) (hc : M.mulVec c = x) (a : Fin r) :
    (quotient M x a).eval = c a := by
  rw [quotient,Term.eval,det_eval,det_eval,← Matrix.cramer_apply,
    Matrix.cramer_eq_adjugate_mulVec,← hc,Matrix.mulVec_mulVec,
    Matrix.adjugate_mul,Matrix.smul_mulVec,Matrix.one_mulVec,Pi.smul_apply,smul_eq_mul,
    mul_div_cancel_left₀ _ hm]

variable [DecidableEq I] [Fintype I] {n : I → ℕ} {J : Finset I}
  {T : Tensor K n} {F : Frame n}

omit [Fintype I] in
theorem Frame.independent (hd : (F.matrix J T).det ≠ 0) :
    LinearIndependent K ((flatten T J).row ∘ F.rows J) := by
  have hi := linearIndependent_row_iff_isUnit.mpr
    ((isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hd))
  exact LinearIndependent.of_comp (LinearMap.funLeft K K (F.cols J)) hi

theorem Frame.span (hd : (F.matrix J T).det ≠ 0) (hr : F.r = cutRank T J) :
    Submodule.span K (Set.range ((flatten T J).row ∘ F.rows J)) =
    Submodule.span K (Set.range (flatten T J).row) := by
  apply Submodule.eq_of_le_of_finrank_eq
  · apply Submodule.span_mono
    rintro _ ⟨i,rfl⟩
    exact ⟨_,rfl⟩
  rw [finrank_span_eq_card (Frame.independent hd),Fintype.card_fin,
    Matrix.finrank_span_range_row]
  exact hr

def rhs (F : Frame n) (J : Finset I) (T : Tensor K n) (l : Cells n J) : Fin F.r → K :=
  fun t => flatten T J l (F.cols J t)

def coords (F : Frame n) (J : Finset I) (T : Tensor K n) (l : Cells n J)
    (k : Fin F.r) : K :=
  (quotient (F.matrix J T).transpose (rhs F J T l) k).eval

theorem expansion (hd : (F.matrix J T).det ≠ 0) (hr : F.r = cutRank T J)
    (l : Cells n J) (x : Coord n) :
    ∑ k, coords F J T l k * T (fill J (F.rows J k) x) = T (fill J l x) := by
  have h : (flatten T J).row l ∈
      Submodule.span K (Set.range ((flatten T J).row ∘ F.rows J)) := by
    rw [Frame.span hd hr]
    exact Submodule.subset_span ⟨l,rfl⟩
  obtain ⟨c,hc⟩ := (Submodule.mem_span_range_iff_exists_fun K
    (v := (flatten T J).row ∘ F.rows J)).mp h
  have he : (F.matrix J T).transpose.mulVec c = rhs F J T l := by
    funext i
    have hh := congrFun hc (F.cols J i)
    rw [Finset.sum_apply] at hh
    rw [Matrix.mulVec_apply,dotProduct]
    simp_rw [mul_comm _ (c _)]
    exact hh
  have ht : (F.matrix J T).transpose.det ≠ 0 := by rw [det_transpose]; exact hd
  have hw := congrFun hc (fun i => x i)
  rw [Finset.sum_apply] at hw
  simp only [coords,quotient_eq ht he]
  exact hw

end TTOrder.Recover
