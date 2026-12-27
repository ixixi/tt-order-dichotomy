module
public import TTOrder.Cost.Local.Equations

/-! Point evaluation on a flat train. The fold begins at the scalar
right boundary. A guard can restrict intermediate storage provided
that it preserves each genuine suffix vector. -/

@[expose] public section
namespace TTOrder.FlatPoint

open Encoding

abbrev Slice (K : Type) := Flat.Block K × ℕ

variable {K I : Type} [Field K] {n : I → ℕ} {w : List I} {p q N : ℕ}

def cell (t : Slice K) (v : List K) (i : ℕ) : K :=
  ((List.range t.1.2.2.1).map fun k => Local.coreAt t.1 t.2 i k * v.getD k 0).sum

def act (t : Slice K) (v : List K) : List K :=
  (List.range t.1.2.1).map (cell t v)

def sweep (guard : List K → List K) (u : Flat.Data K) (x : List ℕ) : List K :=
  (u.zip x).foldr (fun t v => guard (act t v)) [1]

def value (guard : List K → List K) (u : Flat.Data K) (x : List ℕ) : K :=
  (sweep guard u x).getD 0 0

def vector (a : Coord n) (C : Train K n w p) : List K :=
  List.ofFn fun r => C.run a r 0

theorem component (a : Coord n) (C : Train K n w p) (r : Fin p) :
    (vector a C).getD r.val 0 = C.run a r 0 := by
  simp only [vector,List.getD_eq_getElem?_getD,List.getElem?_ofFn,dite_eq_left r.isLt]
  rfl

theorem act_vector (a : Coord n) {i : I} (G : Core K (n i) p q) (C : Train K n w q) :
    act (Flat.block G,(a i).val) (vector a C) = vector a (Train.cons (i := i) G C) := by
  rw [act,show (Flat.block G).2.1 = p from rfl,← Fixed.range_pos,List.map_map]
  unfold vector
  rw [List.ofFn_eq_map (n := p)]
  apply List.map_congr_left
  intro r _
  change ((List.range q).map fun k => Local.coreAt (Flat.block G) (a i).val r.val k *
    (vector a C).getD k 0).sum = (Train.cons (i := i) G C).run a r 0
  rw [Local.sum_range,Train.run,Matrix.mul_apply]
  simp only [component,Local.core_value]

def Stable (guard : List K → List K) (a : Coord n) :
    {w : List I} → {p : ℕ} → Train K n w p → Prop
  | _,_,.nil => True
  | _,_,.cons G C => Stable guard a C ∧ guard (vector a (.cons G C)) = vector a (.cons G C)

theorem sweep_data (guard : List K → List K) (a : Coord n) (C : Train K n w p)
    (h : Stable guard a C) :
    sweep guard (Flat.data C) (w.map fun i => (a i).val) = vector a C := by
  induction C with
  | nil =>
    change [1] = vector a .nil
    simp [vector,Train.run,List.ofFn_succ]
  | @cons i w p q G C ih =>
    rw [Stable] at h
    rw [sweep,Flat.data,List.map_cons,List.zip_cons_cons,List.foldr_cons]
    change guard (act (Flat.block G,(a i).val)
      (sweep guard (Flat.data C) (w.map fun k => (a k).val))) = _
    rw [ih h.1,act_vector]
    exact h.2

theorem value_data {guard : List K → List K} (X : Input K) (a : Coord X.n)
    (h : Stable guard a X.train) :
    value guard (Flat.data X.train) ((List.finRange X.d).map fun i => (a i).val) = X.eval a := by
  rw [value,sweep_data guard a _ h]
  exact component a X.train 0

theorem stable_of_length {guard : List K → List K}
    (hg : ∀ v, v.length ≤ N → guard v = v) (a : Coord n) (C : Train K n w p)
    (hw : ∀ t ≤ w.length, C.bond t ≤ N) :
    Stable guard a C := by
  induction C with
  | nil => trivial
  | @cons i w p q G C ih =>
    rw [Stable]
    refine ⟨ih (fun k hk => hw (k+1) (Nat.succ_le_succ hk)),hg _ ?_⟩
    rw [vector,List.length_ofFn]
    exact hw 0 (Nat.zero_le _)

theorem suffix_word (a : Coord n) (C : Train ℚ n w p)
    (hc : Height.payload (coefficients C) ≤ N) (r : Fin p) :
    (rationals.put (C.run a r 0)).length ≤ 6*N + 11 := by
  have hd := (Height.denom_bound _).trans (Nat.pow_le_pow_right (by decide) hc)
  have ha := (Height.run C a r).word (Height.denom_pos _) hd
  omega

theorem stable_rational {guard : List ℚ → List ℚ}
    (hg : ∀ v, v.length ≤ N → (∀ y ∈ v, (rationals.put y).length ≤ 6*N+11) → guard v = v)
    (a : Coord n) (C : Train ℚ n w p) (hw : ∀ t ≤ w.length, C.bond t ≤ N)
    (hc : Height.payload (coefficients C) ≤ N) :
    Stable guard a C := by
  induction C with
  | nil => trivial
  | @cons i w p q G C ih =>
    rw [Stable]
    refine ⟨ih (fun k hk => hw (k+1) (Nat.succ_le_succ hk)) ?_,hg _ ?_ ?_⟩
    · rw [coefficients,Height.payload_append] at hc
      omega
    · rw [vector,List.length_ofFn]
      exact hw 0 (Nat.zero_le _)
    · intro y hy
      obtain ⟨r,rfl⟩ := List.mem_ofFn.mp hy
      exact suffix_word a _ hc r

end TTOrder.FlatPoint
