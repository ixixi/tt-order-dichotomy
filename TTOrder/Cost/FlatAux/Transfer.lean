module

public import TTOrder.Cost.FlatAux.Layer

/-! The raw computation remains over the input field. Its image in
the ambient field uses the same pivot and the prescribed endpoint map. -/

@[expose] public section
namespace TTOrder.FlatAux
open Auxiliary Product Encoding
open Product.Placement

variable {K F : Type} [Field K] [Field F] {d j m p q : ℕ} {n : Fin d → ℕ}
  {L R B : Finset (Fin d)} {z : FlatPivot.Raw K} {w : List (Fin d)}
variable {D : Prepare.Data K n L R j} {hd : Disjoint L R} {T : Tensor K n}

abbrev over (φ : K →+* F) (hv : D.Valid T hd) : Pivot (fun x => φ (T x)) L R j :=
  (D.map φ).pivot _ hd (hv.map φ)

theorem wts_map (φ : K →+* F) (hz : FlatPivot.Represents z D) (hv : D.Valid T hd)
    (B : Finset (Fin d)) (c : Fin (j*j)) (i : Fin d) (x : Fin (n i+1)) (k : Fin (n i)) :
    φ (wts (n := n) j L R B z c i x k) = Compressed.weights (over φ hv) B c i x k := by
  by_cases hl : i ∈ L
  · have he := hz.left (finProdFinEquiv.symm c).1 ⟨i,hl⟩
    simp [FlatPivot.pos] at he
    simp [wts,FlatChannels.probe,Partial.probe,Partial.flags,hl,he,Fin.val_inj,apply_ite φ,
      Compressed.weights,weight,over,Prepare.Data.pivot,Prepare.Data.map]
  by_cases hr : i ∈ R
  · have he := hz.right (finProdFinEquiv.symm c).2 ⟨i,hr⟩
    simp [FlatPivot.pos] at he
    simp [wts,FlatChannels.probe,Partial.probe,Partial.flags,hl,hr,he,Fin.val_inj,apply_ite φ,
      Compressed.weights,weight,over,Prepare.Data.pivot,Prepare.Data.map]
  have he := congrArg φ (hz.base i k)
  unfold FlatPivot.weight at he
  by_cases hb : i ∈ B
  · cases x using Fin.cases with
    | zero =>
      simpa [wts,Partial.probe,FlatChannels.probe,Partial.flags,hl,hr,hb,Compressed.weights,weight,over,
        Prepare.Data.pivot,Prepare.Data.map,splice,rest] using he
    | succ x =>
      simp [wts,FlatChannels.probe,Partial.flags,hl,hr,hb,Compressed.weights,weight,over,
        Prepare.Data.pivot,Prepare.Data.map,splice,rest,Fin.val_inj,apply_ite φ]
  simpa [wts,Partial.probe,FlatChannels.probe,Partial.flags,hl,hr,hb,Compressed.weights,weight,over,
    Prepare.Data.pivot,Prepare.Data.map,splice] using he

theorem cov_map (φ : K →+* F) (hz : FlatPivot.Represents z D) (hv : D.Valid T hd)
    (B : Finset (Fin d)) (x : Coord (size n)) (c : Fin (j*j)) :
    φ (Oracle.scalar T (Batch.cov (wts j L R B z) x c)) =
      Oracle.scalar (fun u => φ (T u)) (Batch.cov (Compressed.weights (over φ hv) B) x c) := by
  simp only [Oracle.scalar,map_sum,map_mul,map_prod,Batch.cov]
  refine Finset.sum_congr rfl fun a _ => congrArg (_ * ·) ?_
  exact Finset.prod_congr rfl fun i _ => wts_map φ hz hv B c i _ _

variable {H U : Finset (Finset (Fin d))} {A : Subalgebra F (Matrix (Fin j) (Fin j) F)}
  {O : Output K} {t : Three F A}

theorem value_eq (φ : K →+* F) (C : Train K n (List.finRange d) 1)
    (hz : FlatPivot.Represents z D) (hv : D.Valid C.eval hd)
    (hf : UniformFamily (over φ hv).V H U A) (hb : B ∈ U)
    (ho : Realizes φ O (over φ hv) t) :
    ∃ f : Labels n → Mat F,
      (fun x => φ ((Batch.build (wts j L R B z) (endpoint j O) C).eval x)) = tensor f ∧
      f (fun _ => none) = 1 ∧
      ∀ Q, cutRank (tensor f) (cut Q) = Selection.test hf B t.kind Q := by
  obtain ⟨W,h1,hr,J,hJ,he⟩ := ho
  refine ⟨fun x => W (Selection.block hf B ∅ x x),?_,by simp only [Selection.block_base,h1],?_⟩
  case refine_2 =>
    intro Q
    rw [← cut_test hf B t Q,tensor_rank,tensor_rank]
    exact hr _ _ (fun x y => Selection.block hf B ∅ (mix Q x y) (mix Q x y))
  let P := over φ hv
  funext x
  let a : A := ⟨P.factor B (rest P (labels x)),hf.contains B hb (P.factor_mem _ _)⟩
  have ha : a.val * P.minor = (P.A (splice B (rest P (labels x)) P.base)).submatrix P.a P.b :=
    Matrix.nonsing_inv_mul_cancel_right _ _ P.unit_det
  have hj := hJ a
  rw [ha] at hj
  have eq : Selection.block hf B ∅ (labels x) (labels x) = a := by
    apply Subtype.ext
    rw [Selection.block_val hf hb,splice_self]
  rw [Batch.build_eval,tensor,eq]
  erw [← hj,Compressed.expand,← finProdFinEquiv.sum_comp,Fintype.sum_prod_type]
  simp only [map_sum,map_mul]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro k _
  rw [Oracle.weighted_eval C (List.nodup_finRange _) (List.toFinset_finRange _),
    cov_map φ hz hv,Compressed.cov_weights]
  have hcoef := he (finProdFinEquiv (i,k)) (x none) (x (some none))
  rw [Equiv.symm_apply_apply] at hcoef
  exact congrArg (_ * ·) hcoef

end TTOrder.FlatAux
