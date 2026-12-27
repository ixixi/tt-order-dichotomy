module

public import TTOrder.Upper.Selection.Orders

/-! Two endpoint axes turn a matrix-valued function of labels into a
scalar tensor. The extra label on each physical axis selects the pivot
evaluation, as in the block tests. -/

@[expose] public section
namespace TTOrder.Auxiliary

open Product.Placement Finset

variable {I K : Type} {n : I → ℕ}

abbrev Axis (I : Type) := Option (Option I)

def axis (i : I) : Axis I := some (some i)

theorem axis_injective : Function.Injective (axis (I := I)) := by
  intro i j h
  simpa [axis] using h

def size (n : I → ℕ) : Axis I → ℕ
  | none | some none => 3
  | some (some i) => n i + 1

def labels (x : Coord (size n)) : Labels n :=
  fun i => finSuccEquiv (n i) (x (axis i))

def pack (x : Labels n) (u v : Fin 3) : Coord (size n)
  | none => u
  | some none => v
  | some (some i) => (finSuccEquiv (n i)).symm (x i)

@[simp] theorem labels_pack (x : Labels n) (u v : Fin 3) : labels (pack x u v) = x := by
  funext i
  exact (finSuccEquiv (n i)).apply_symm_apply (x i)

abbrev Mat (K : Type) := Matrix (Fin 3) (Fin 3) K

def tensor (f : Labels n → Mat K) : Tensor K (size n) :=
  fun x => f (labels x) (x none) (x (some none))

def start : Finset (Axis I) := {none}
def stop : Finset (Axis I) := {some none}

variable [DecidableEq I]

def cut (Q : Finset I) := insert (none : Axis I) (Q.image axis)

@[simp] theorem mem_cut (i : I) (Q : Finset I) : axis i ∈ cut Q ↔ i ∈ Q := by
  simp [cut,axis]

@[simp] theorem left_mem (Q : Finset I) : none ∈ cut Q := mem_insert_self ..

@[simp] theorem right_notMem (Q : Finset I) : some none ∉ cut Q := by simp [cut,axis]

theorem start_subset (Q : Finset I) : start ⊆ cut Q := singleton_subset_iff.mpr (left_mem Q)

theorem diff (Q : Finset I) : cut Q \ start = Q.image axis := by
  ext a
  rcases a with _ | (_ | i) <;> simp [start,cut,axis]

theorem diff_card (Q : Finset I) : (cut Q \ start).card = Q.card := by
  rw [diff,card_image_of_injective _ axis_injective]

def mix (Q : Finset I) (x y : Labels n) : Labels n := fun i => if i ∈ Q then x i else y i

variable [Fintype I] [Field K]

/-- Repetitions of a row or column caused by the unused labels do not
change rank. All pairs of endpoint coordinates are represented. -/
theorem tensor_rank (f : Labels n → Mat K) (Q : Finset I) :
    cutRank (tensor f) (cut Q) = (Frozen.blocks fun x y => f (mix Q x y)).rank := by
  let M := Frozen.blocks fun x y => f (mix Q x y)
  let r (x : Coord (size n)) : Labels n × Fin 3 := (labels x,x none)
  let c (x : Coord (size n)) : Labels n × Fin 3 := (labels x,x (some none))
  have he : fullCut (tensor f) (cut Q) = M.submatrix r c := by
    ext x y
    have hm : labels (patch (cut Q) x y) = mix Q (labels x) (labels y) := by
      funext i
      by_cases hi : i ∈ Q <;> simp [labels,patch,mix,hi]
    simp [fullCut,tensor,hm,patch,M,r,c,Frozen.blocks]
  rw [← fullCut_rank _ _ (pack (fun _ => none) 0 0),he]
  refine le_antisymm (M.rank_submatrix_le ..) ?_
  let a (x : Labels n × Fin 3) := pack x.1 x.2 0
  let b (y : Labels n × Fin 3) := pack y.1 0 y.2
  have hr : r ∘ a = id := by funext x; simp [r,a,pack]
  have hc : c ∘ b = id := by funext y; simp [c,b,pack]
  have h := (M.submatrix r c).rank_submatrix_le a b
  rwa [Matrix.submatrix_submatrix,hr,hc,Matrix.submatrix_id_id] at h

end TTOrder.Auxiliary
