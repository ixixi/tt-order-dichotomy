module

public import TTOrder.Cost.FlatAux.Transfer
public import TTOrder.Cost.RawBasis.Passes

/-! Enumerate the physical axes first and the endpoint pair last.
The word of names is then exactly the position order of the raw train. -/

@[expose] public section
namespace TTOrder.FlatAux
open Auxiliary Product Encoding

open Queue RawBasis
variable {K F : Type} [Field K] [Field F] {d j m p q : ℕ} {n : Fin d → ℕ}
  {L R B : Finset (Fin d)} {z : FlatPivot.Raw K} {w : List (Fin d)}

def name (d : ℕ) : Axis (Fin d) ↪ ℕ where
  toFun
    | none => d
    | some none => d+1
    | some (some i) => i.val
  inj' := by
    rintro (_|(_|i)) (_|(_|k)) h <;> simp at h ⊢ <;> omega

def view (d : ℕ) : View (Axis (Fin d)) where
  name := name d
  order := Batch.word (List.finRange d)
  nodup := Batch.ordered (List.nodup_finRange _)
  cover i := List.mem_toFinset.mp (by
    rw [Batch.full (List.toFinset_finRange _)]; exact Finset.mem_univ _)

theorem ground (d : ℕ) : (view d).order.map (view d).name = List.range (d+2) := by
  change (Batch.word (List.finRange d)).map (name d) = _
  rw [Batch.word,List.map_append,List.map_map,List.range_succ,List.range_succ,← Fixed.range_pos]
  simp only [List.append_assoc]
  rfl

theorem index_name (i : ℕ) (hi : i < (view d).order.length) :
    (view d).name ((view d).order[i]) = i := by
  have hm := congrArg (fun l : List ℕ => l[i]?) (ground d)
  rw [List.getElem?_map,List.getElem?_eq_getElem hi,Option.map_some,List.getElem?_range (show i < d + 2 by simpa [view,Batch.length] using hi)] at hm
  exact Option.some.inj hm

def goal (d : ℕ) (b : Word) := ((List.range d).filter fun i => decide (i ∈ b)) ++ [d]

theorem goal_eq (b : Word) : (view d).key (cut (side d b)) = goal d b := by
  unfold View.key
  change ((Batch.word (List.finRange d)).filter _).map (name d) = _
  rw [Batch.word,List.filter_append,List.filter_map,List.map_append,List.map_map]
  rw [goal,← Fixed.range_pos,List.filter_map]
  simp [side,name,Function.comp_def]
  exact fun _ _ => rfl

theorem start_eq (d : ℕ) : (view d).key start = [d] := FlatBook.singleton (view d) none

omit [Field K] in
theorem tiles (C : Train K (size n) (Batch.word (List.finRange d)) 1)
    (S : Finset (Axis (Fin d))) :
    RawBasis.tiles (Flat.data C) ((view d).key S) = track S C := by
  unfold RawBasis.tiles
  apply List.ext_getElem
  · simp [Flat.length,track_length]
  intro i hi hj
  have hu : i < (view d).order.length := by rwa [track_length] at hj
  have he := track_at S C i hu
  rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hj,Option.getD_some] at he
  rw [he,List.getElem_map,List.getElem_range]
  have hm := (view d).mem S ((view d).order[i])
  rw [index_name] at hm
  simp only [hm]
  rfl

end TTOrder.FlatAux
