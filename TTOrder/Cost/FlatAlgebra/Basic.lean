module

public import TTOrder.Cost.Prepare.Represent
public import TTOrder.Cost.RawBasis.Select
public import TTOrder.Minors

/-! Encode a list of square matrices as rows. Keeping a row precisely
when the prefix rank increases gives the same indices over any field
extension. -/

@[expose] public section
namespace TTOrder.FlatAlgebra

open Submodule Module
open Prepare (Mat space)
variable {K F : Type} [Field K] [Field F] {j : ℕ}

def flatten : Mat K j →ₗ[K] (Fin (j*j) → K) where
  toFun a i := a (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem flatten_injective : Function.Injective (flatten : Mat K j →ₗ[K] (Fin (j*j) → K)) := by
  intro a b h
  ext i k
  have he := congrFun h (finProdFinEquiv (i,k))
  let t : Fin j × Fin j := (i,k)
  change a (finProdFinEquiv.symm (finProdFinEquiv t)).1
      (finProdFinEquiv.symm (finProdFinEquiv t)).2 =
    b (finProdFinEquiv.symm (finProdFinEquiv t)).1
      (finProdFinEquiv.symm (finProdFinEquiv t)).2 at he
  rw [Equiv.symm_apply_apply] at he
  exact he

def row (a : Mat K j) : List K := (List.finRange (j*j)).map (flatten a)

theorem row_eq (a : Mat K j) : RawBasis.view (j*j) (row a) = flatten a := by
  ext i; simp [row,RawBasis.view,List.getD_eq_getElem?_getD]

variable (x : List (Mat K j))

noncomputable def dimension := (RawBasis.matrix (x.map row) (j*j)).rank

theorem dimension_eq : dimension x = finrank K (space x) := by
  have he : RawBasis.space (x.map row) (j*j) = (space x).map flatten := by
    rw [RawBasis.space,space,map_span]
    congr 1
    ext v
    constructor
    · rintro ⟨a,ha,rfl⟩
      obtain ⟨b,hb,rfl⟩ := List.mem_map.mp ha
      exact ⟨b,hb,(row_eq b).symm⟩
    · rintro ⟨b,hb,rfl⟩
      exact ⟨row b,List.mem_map.mpr ⟨b,hb,rfl⟩,row_eq b⟩
  rw [dimension,← RawBasis.dimension,he]
  exact (Submodule.equivMapOfInjective _ flatten_injective _).finrank_eq.symm

theorem dimension_le : dimension x ≤ j*j := Matrix.rank_le_width _

theorem dimension_map (φ : K →+* F) : dimension (x.map φ.mapMatrix) = dimension x := by
  let y := (x.map φ.mapMatrix).map row
  let z := x.map row
  let e : Fin z.length ≃ Fin y.length := finCongr (by simp [z,y])
  have he : RawBasis.matrix y (j*j) = Matrix.reindex e (Equiv.refl _)
      ((RawBasis.matrix z (j*j)).map φ) := by
    ext i a
    change RawBasis.view _ (y.getD i.val []) a = φ (RawBasis.view _ (z.getD (e.symm i).val []) a)
    rw [show y.getD i.val [] = y[i.val] by simp [List.getD_eq_getElem?_getD],
      show z.getD (e.symm i).val [] = z[(e.symm i).val] by simp [List.getD_eq_getElem?_getD]]
    dsimp only [y,z]
    rw [List.getElem_map,List.getElem_map,List.getElem_map,row_eq,row_eq]
    rfl
  change (RawBasis.matrix y (j*j)).rank = (RawBasis.matrix z (j*j)).rank
  rw [he,Matrix.rank_reindex,matrix_rank_map]

noncomputable def first (k : ℕ) : List (Mat K j) :=
  ((List.range k).filter fun i => decide (dimension (x.take i) < dimension (x.take (i+1)))).map
    fun i => x.getD i 0

noncomputable def prune := first x x.length

theorem first_spec (k : ℕ) (hk : k ≤ x.length) :
    (first x k).length ≤ dimension (x.take k) ∧ space (first x k) = space (x.take k) := by
  induction k with
  | zero => simp [first]
  | succ k ih =>
    obtain ⟨hl,hs⟩ := ih (by omega)
    have hm : space (x.take k) ≤ space (x.take (k+1)) := by
      rw [List.take_succ_eq_append_getElem hk]
      exact span_mono (fun _ h => List.mem_append_left _ h)
    have hstep : first x (k+1) = first x k ++
        (if dimension (x.take k) < dimension (x.take (k+1)) then [x[k]] else []) := by
      simp only [first,List.range_succ,List.filter_append,List.map_append]
      split <;> simp_all [List.getD_eq_getElem?_getD,show k < x.length from hk]
    rw [hstep]
    by_cases h : dimension (x.take k) < dimension (x.take (k+1))
    · rw [ite_eq_left h]
      refine ⟨by simp; omega,?_⟩
      rw [List.take_succ_eq_append_getElem hk]
      have ha (l : List (Mat K j)) :
          space (l ++ [x[k]]) = space l ⊔ space [x[k]] := by
        rw [space,space,space,← span_union]
        congr 1
        ext; simp [or_comm]
      rw [ha,ha,hs]
    · rw [ite_eq_right h,List.append_nil,hs]
      rw [dimension_eq,dimension_eq] at h
      have he := Submodule.eq_of_le_of_finrank_le hm (le_of_not_gt h)
      rw [dimension_eq] at hl ⊢
      exact ⟨he ▸ hl,he⟩

theorem prune_spec : (prune x).length ≤ dimension x ∧ space (prune x) = space x := by
  simpa [prune] using first_spec x x.length le_rfl

theorem prune_map (φ : K →+* F) : prune (x.map φ.mapMatrix) = (prune x).map φ.mapMatrix := by
  simp only [prune,first,List.length_map,← List.map_take,dimension_map,List.map_map]
  apply List.map_congr_left
  intro i hi
  have h := List.mem_range.mp (List.mem_filter.mp hi).1
  simp [List.getD_eq_getElem?_getD,h]

end TTOrder.FlatAlgebra
