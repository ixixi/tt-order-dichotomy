module

public import TTOrder.Cost.FlatAlgebra
public import TTOrder.Cost.Prepare.Uniform
public import TTOrder.Cost.Queue.Keys

/-! Enumerate four occupied or empty generator slots. Keep the first
admissible list of minimum dimension and the required number of
blocks it covers. Computations on lists use no ordering of axes. -/

@[expose] public section
namespace TTOrder.FlatSelect

open Prepare (Mat central)
open FlatAlgebra (basis dimension contains)
variable {I J K : Type} [DecidableEq I] [DecidableEq J] [Field K] [DecidableEq K] {j : ℕ}

def slots (l : List I) : ℕ → List (List I)
  | 0 => [[]]
  | t+1 =>
    let s := slots l t
    s ++ l.flatMap fun i => s.map (i :: ·)

theorem slots_eq (l : List I) (t : ℕ) :
    (slots l t).map List.toFinset = Prepare.slots l t := by
  induction t with
  | zero => simp [slots,Prepare.slots]
  | succ t ih =>
    rw [slots,Prepare.slots,← ih]
    simp only [List.map_append,List.map_flatMap,List.map_map,Function.comp_def,List.toFinset_cons]

omit [DecidableEq I] [DecidableEq J] in
theorem slots_map (f : I → J) (l : List I) (t : ℕ) :
    slots (l.map f) t = (slots l t).map (List.map f) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [slots,slots,ih]
    simp only [List.map_append,List.map_flatMap,List.flatMap_map,List.map_map,Function.comp_def,List.map_cons]

def winners (f : I → ℕ) (l : List I) := l.filter fun a => l.all fun b => decide (f a ≤ f b)

omit [DecidableEq I] in
theorem winners_eq (f : I → ℕ) (l : List I) : (winners f l).head? = l.argmin f := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.argmin_cons]
    cases ht : l.argmin f with
    | none =>
      obtain rfl := List.argmin_eq_none.mp ht
      simp [winners]
    | some x =>
      have hx : x ∈ l.argmin f := ht
      have hm := List.argmin_mem hx
      have hmin := fun b hb => List.le_of_mem_argmin (f := f) (a := b) hb hx
      by_cases h : f x < f a
      · have hn : (l.all fun b => decide (f a ≤ f b)) = false := by
          rw [Bool.eq_false_iff]
          exact fun h' => h.not_ge (of_decide_eq_true (List.all_eq_true.mp h' x hm))
        have he : l.filter (fun b => decide (f b ≤ f a) && l.all (fun c => decide (f b ≤ f c))) =
            winners f l := by
          apply List.filter_congr
          intro b _
          cases hu : l.all (fun c => decide (f b ≤ f c)) with
          | false => simp
          | true =>
            have hb := of_decide_eq_true (List.all_eq_true.mp hu x hm)
            simp [hb.trans h.le]
        simp only [winners] at ih ⊢
        rw [List.filter_cons]
        simp only [List.all_cons,hn,Bool.and_false,Bool.false_eq_true,ite_false]
        rw [he]
        simp only [winners,ih,ht,h,ite_true]
      · have hp : l.all (fun b => decide (f a ≤ f b)) = true :=
          List.all_eq_true.mpr fun b hb => decide_eq_true ((le_of_not_gt h).trans (hmin b hb))
        simp [winners,hp,h]

omit [DecidableEq I] [DecidableEq J] in
theorem argmin_map (g : I → J) (f : J → ℕ) (l : List I) :
    (l.map g).argmin f = (l.argmin (f ∘ g)).map g := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.map_cons,List.argmin_cons,List.argmin_cons,ih]
    cases l.argmin (f ∘ g) with
    | none => rfl
    | some x => by_cases h : f (g x) < f (g a) <;> simp [h]

abbrev Output (I K : Type) (j : ℕ) := List I × List (Mat K j) × ℕ

variable (x : I → List (Mat K j)) (l : List I)

noncomputable def pool := l.filter fun i => central (x i)

noncomputable def algebra (g : List I) :=
  basis ((l.filter fun i => decide (i ∈ g)).flatMap x)

noncomputable def covered (g : List I) :=
  (pool x l).filter fun i => contains (algebra x l g) (x i)

noncomputable def dim (g : List I) := dimension (algebra x l g)

noncomputable def enough (g : List I) :=
  decide (familySize (dim x l g) ≤ (covered x l g).length)

noncomputable def options := (slots (pool x l) 4).filter (enough x l)

noncomputable def best := ((winners (dim x l) (options x l)).head?).getD []

noncomputable def run : Output I K j :=
  let g := best x l
  ((covered x l g).take (familySize (dim x l g)),algebra x l g,dim x l g)

end TTOrder.FlatSelect
