module

public import TTOrder.Cost.Prepare.ColumnCost

/-! Bounds for all matrix operations during extraction. A comparison
of two j by j matrices charges j² scalar equality tests. List and
index manipulation are outside the scalar operation model. -/

@[expose] public section
namespace TTOrder.Prepare
open Finset Elimination

variable {I K : Type} [Field K] [DecidableEq K] {j : ℕ}

def matOps (j : ℕ) := j*j*(j*2)

def rounds (x : List (Mat K j)) : ℕ → ℕ
  | 0 => 0
  | t+1 =>
    let y := powers x t
    let z := products x y
    rounds x t + (x.length*y.length*matOps j +
      (shrink (List.finRange j ×ˢ List.finRange j) (z.map flattenMap)).2)

def roundOps (j : ℕ) :=
  let r := j*j
  let p := 4*r * (r+1)
  p * matOps j + cost (r+1+p) r

theorem rounds_cost (x : List (Mat K j)) (hx : x.length ≤ 4*(j*j)) (t : ℕ) :
    rounds x t ≤ t*roundOps j := by
  induction t with
  | zero => exact Nat.zero_le _
  | succ t ih =>
    have hy := powers_size x t
    have hz := (shrink_spec (List.finRange j ×ˢ List.finRange j)
      ((products x (powers x t)).map flattenMap) (by simp)
        (by simp [List.length_product])).2.2.1
    simp only [List.length_map,products,List.length_append,List.length_product,
      Fintype.card_prod,Fintype.card_fin] at hz
    rw [rounds,Nat.succ_mul]
    refine Nat.add_le_add ih (Nat.add_le_add (Nat.mul_le_mul_right _ (Nat.mul_le_mul hx hy))
      (hz.trans ?_))
    unfold cost
    gcongr

def inspectOps (j : ℕ) :=
  let r := j*j
  (r+1)*roundOps j + cost (r+r) r + cost r r

variable [DecidableEq I] {l : List I} {x : I → List (Mat K j)} {G : Finset I}

theorem inspect_cost (h : ∀ i ∈ l, (x i).length ≤ j*j) (hn : l.Nodup)
    (hg : G.card ≤ 4) (i : I) (hi : i ∈ l) :
    let v := generators x l G
    let u := generate v
    rounds v (j*j+1) + cost (u ++ x i).length (j*j) + cost u.length (j*j) ≤ inspectOps j := by
  intro v u
  have hv := rounds_cost v (generator_size h hn hg) (j*j+1)
  have hu : u.length ≤ j*j := generate_size v
  have hi' := h i hi
  rw [List.length_append]
  refine Nat.add_le_add (Nat.add_le_add hv ?_) ?_ <;> unfold cost <;> gcongr

/-- An upper charge for the entire extraction scan. The filter tests
containment for at most d blocks per tuple. Argmin compares two
dimensions per tuple. The selected tuple is used once more. -/
def extractionCharge (j n e : ℕ) :=
  n * (j*j * (j*j) * (matOps j * 2 + j*j)) +
  ((e+1) * (n+3)) * inspectOps j

def extractionOps (j d : ℕ) := extractionCharge j d ((d+1)^4)

omit [Field K] [DecidableEq K] in
theorem extraction_cost (u : Inspect I) (l : List I) {d : ℕ} (hl : l.length ≤ d) :
    extractionCharge j l.length (slots (u.pool l) 4).length ≤ extractionOps j d := by
  have hs : (u.pool l).length ≤ d := (List.length_filter_le _ _).trans hl
  rw [slots_length]
  unfold extractionOps extractionCharge
  gcongr

variable [Fintype I] {n : I → ℕ} {w : List I} {L R : Finset I}
  {D W : ℕ} (C : Train K n w 1) (z : Coord n)

def classOps (d D W : ℕ) :=
  ∑ j ∈ range 5, (channelOps j d D W + extractionOps j d)

def classCharge (P : Product.Pivot C.eval L R j) (F : Finset (Finset I)) :=
  let d := classify C z P F
  let y := enumerate w F
  channelCharge C P z F + extractionCharge j y.length (slots (d.pool y) 4).length

theorem class_cost (P : Product.Pivot C.eval L R j) (F : Finset (Finset I)) (hj : j ≤ 4)
    (hw : C.Bounded W) (hd : ∀ i ∈ w, n i ≤ D) :
    classCharge C z P F ≤ classOps w.length D W := by
  apply (Nat.add_le_add (channel_cost C P z F hw hd)
    (extraction_cost (j := j) (classify C z P F) _ (enumerate_length w F))).trans
  exact single_le_sum (f := fun i => channelOps i w.length D W + extractionOps i w.length)
    (fun _ _ => Nat.zero_le _) (mem_range.mpr (Nat.lt_succ_of_le hj))

end TTOrder.Prepare
