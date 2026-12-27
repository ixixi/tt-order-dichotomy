module

public import TTOrder.Cost.SweepWork.Enumeration

/-! Materialize every cell once, even for a zero residual. Lookups in
the resulting table have no field operations. This prevents a pivot
pass from recomputing the entire expression for any earlier cell. -/

@[expose] public section
namespace TTOrder.SweepWork
open Elimination
variable {K X L : Type} [Field K] [DecidableEq X]

def lookup (l : List (X × K)) (i : X) : K :=
  ((l.find? fun x => decide (x.1 = i)).map Prod.snd).getD 0

def capture (cols : List X) (t : X → Term K) : X → K :=
  lookup (cols.map fun x => (x,(t x).eval))

theorem capture_spec {cols : List X} (hall : ∀ i, i ∈ cols) (t : X → Term K) :
    capture cols t = fun x => (t x).eval := by
  funext i
  unfold capture lookup
  cases e : (cols.map fun x => (x,(t x).eval)).find? (fun x => decide (x.1 = i)) with
  | none =>
    exact (List.find?_eq_none.mp e (i,(t i).eval)
      (List.mem_map.mpr ⟨i,hall i,rfl⟩) (by simp)).elim
  | some v =>
    have h : v.1 = i := by simpa only [decide_eq_true_eq] using List.find?_some e
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp (List.mem_of_find?_eq_some e)
    change x = i at h
    subst x
    rfl

def residual (i : X) (u v : Work K X L) (k : X) : Term K :=
  .sub (.val (v.1 k)) (.mul (.div (.val (v.1 i)) (.val (u.1 i))) (.val (u.1 k)))

omit [Field K] [DecidableEq X] in
theorem residual_ops (i : X) (u v : Work K X L) (k : X) :
    (residual i u v k).ops = 3 := rfl

def refresh (cols : List X) (i : X) (u v : Work K X L) : Work K X L :=
  (capture cols (residual i u v),v.2)

theorem refresh_eq {cols : List X} (hall : ∀ i, i ∈ cols) (i : X) (u : Work K X L) :
    refresh cols i u = clear i u := by
  funext v
  unfold refresh
  rw [capture_spec hall]
  rfl

variable [DecidableEq K]

def pass (cols : List X) : List X → List (Work K X L) → List (Record K X L) × ℕ
  | [],_ => ([],0)
  | i::is,W =>
    match choose i W with
    | none =>
      let r := pass cols is W
      (r.1, W.length + r.2)
    | some u =>
      let r := pass cols is (W.map (refresh cols i u))
      (u.2::r.1, W.length * (1 + 3 * cols.length) + r.2)

theorem pass_eq [Fintype X] {cols : List X} (hall : ∀ i, i ∈ cols)
    (hlen : cols.length = Fintype.card X) (l : List X) (W : List (Work K X L)) :
    pass cols l W = scan l W := by
  induction l generalizing W with
  | nil => rfl
  | cons i l ih =>
    rw [pass,scan]
    cases choose i W with
    | none => simp only [ih]
    | some u => simp only [ih,refresh_eq hall,hlen]

variable [FinEnum X]

def pivots (B : List (Record K X L)) := pass (enum X) (enum X) (B.map start)

theorem pivots_eq [Fintype X] (B : List (Record K X L)) :
    pivots B = select (enum X) B :=
  pass_eq (fun i => FinEnum.mem_toList i) (enum_size X) _ _

theorem pivots_spec [Fintype X] (B : List (Record K X L)) :
    let R := pivots B
    (∀ x ∈ R.1, x ∈ B) ∧ R.1.length ≤ Fintype.card X ∧
      R.2 ≤ cost B.length (Fintype.card X) ∧
      ∀ g : (X → K) →ₗ[K] K, (∀ a ∈ R.1, g a.1 = 0) → ∀ x ∈ B, g x.1 = 0 := by
  rw [pivots_eq]
  exact selection (enum X) B (fun i => FinEnum.mem_toList i) (enum_size X)

end TTOrder.SweepWork
