module

public import TTOrder.Cost.FlatSelect.Basic

/-! Match list computations to the finite-set inspection. Choices are
preserved when the indices are replaced by injective external keys. -/

@[expose] public section
namespace TTOrder.FlatSelect

open Prepare (Mat Inspect)
open FlatAlgebra (basis dimension inspect contains)
variable {I J K : Type} [DecidableEq I] [DecidableEq J] [Field K] [DecidableEq K] {j : ℕ}
  (x : I → List (Mat K j)) (l : List I)

omit [DecidableEq K] in
theorem algebra_eq (g : List I) :
    algebra x l g = basis (Prepare.generators x l g.toFinset) := by
  simp [algebra,Prepare.generators]

theorem dim_eq (g : List I) : dim x l g = (inspect x l).dim g.toFinset := by
  rw [dim,algebra_eq]
  rfl

theorem covered_eq (g : List I) :
    covered x l g = ((inspect x l).pool l).filter ((inspect x l).contains g.toFinset) := by
  simp only [covered,algebra_eq]
  rfl

theorem enough_eq (g : List I) :
    enough x l g = (inspect x l).enough ((inspect x l).pool l) g.toFinset := by
  rw [enough,dim_eq,covered_eq]
  rfl

theorem options_eq :
    (options x l).map List.toFinset = (inspect x l).options ((inspect x l).pool l) := by
  rw [Inspect.options,← slots_eq,List.filter_map]
  have he : enough x l =
      (inspect x l).enough ((inspect x l).pool l) ∘ List.toFinset := funext (enough_eq x l)
  rw [options,he]
  rfl

theorem best_eq :
    (best x l).toFinset = (inspect x l).best ((inspect x l).pool l) := by
  rw [Inspect.best,← options_eq,argmin_map]
  have he : (inspect x l).dim ∘ List.toFinset = dim x l := (funext (dim_eq x l)).symm
  rw [he,best,winners_eq]
  cases (options x l).argmin (dim x l) <;> rfl

theorem run_eq :
    let d := inspect x l
    run x l = ((d.extract l).2,basis (Prepare.generators x l (d.extract l).1),
      d.dim (d.extract l).1) := by
  simp only [run,covered_eq,dim_eq,algebra_eq,best_eq,Inspect.extract,Inspect.selected]

variable (f : I → J) (hf : Function.Injective f) (y : J → List (Mat K j))

omit [DecidableEq I] [DecidableEq J] in
theorem pool_map : pool y (l.map f) = (pool (y ∘ f) l).map f := List.filter_map

include hf
omit [DecidableEq K] in
theorem algebra_map (g : List I) : algebra y (l.map f) (g.map f) = algebra (y ∘ f) l g := by
  simp [algebra,List.filter_map,hf.eq_iff,List.flatMap_map,Function.comp_def]

theorem covered_map (g : List I) :
    covered y (l.map f) (g.map f) = (covered (y ∘ f) l g).map f := by
  simp only [covered,pool_map,algebra_map l f hf,List.filter_map]
  rfl

omit [DecidableEq K] in
theorem dim_map (g : List I) : dim y (l.map f) (g.map f) = dim (y ∘ f) l g := by
  rw [dim,dim,algebra_map l f hf]

theorem options_map : options y (l.map f) = (options (y ∘ f) l).map (List.map f) := by
  rw [options,pool_map,slots_map,List.filter_map,options]
  have he : enough y (l.map f) ∘ List.map f = enough (y ∘ f) l := by
    funext g
    simp only [Function.comp_apply,enough,dim_map l f hf,covered_map l f hf,List.length_map]
  rw [he]

theorem best_map : best y (l.map f) = (best (y ∘ f) l).map f := by
  rw [best,winners_eq,options_map l f hf,argmin_map]
  have he : dim y (l.map f) ∘ List.map f = dim (y ∘ f) l := funext (dim_map l f hf y)
  rw [he,best,winners_eq]
  cases (options (y ∘ f) l).argmin (dim (y ∘ f) l) <;> rfl

theorem run_map : run y (l.map f) = ((run (y ∘ f) l).1.map f,(run (y ∘ f) l).2) := by
  simp only [run,best_map l f hf,covered_map l f hf,dim_map l f hf,
    algebra_map l f hf,List.map_take]

end TTOrder.FlatSelect
