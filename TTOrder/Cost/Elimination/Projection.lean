module

public import TTOrder.Cost.Elimination.Invariant

/-! Recover one residual as a coordinate in a matrix of original
entries. Add an extra column k and a unit row supported there. The
coefficient of the unit row is the residual at k. -/

@[expose] public section
namespace TTOrder.Elimination

variable {K X L : Type} [Field K] {P : Finset (X → K)} {J : Finset X}
  {A : (X → K) → Prop} {W : List (Work K X L)}

def probe (J : Finset X) (k : X) : (X → K) →ₗ[K] (Option ↥J → K) where
  toFun x i := match i with
    | none => x k
    | some a => x a.val
  map_add' x y := by funext i; cases i <;> rfl
  map_smul' c x := by funext i; cases i <;> rfl

def unitRow (J : Finset X) : Option ↥J → K
  | none => 1
  | some _ => 0

def augmented (P : Finset (X → K)) (J : Finset X) (k : X) :
    Matrix (Option ↥P) (Option ↥J) K :=
  Matrix.of fun p => match p with
    | none => unitRow J
    | some x => probe J k x.val

def original (p : Option ↥P) : X → K := p.elim 0 Subtype.val

def flag (p : Option ↥P) : K := p.elim 1 (fun _ => 0)

theorem aug_col (k : X) (p : Option ↥P) (a : ↥J) :
    augmented P J k p (some a) = original p a.val := by cases p <;> rfl

theorem aug_last (J : Finset X) (k : X) (p : Option ↥P) :
    augmented P J k p none = original p k + flag p := by
  cases p with
  | none => exact (zero_add _).symm
  | some x => exact (add_zero _).symm

theorem projection_mem (h : Stage A P J W) {v : Work K X L} (hv : v ∈ W) (k : X) :
    probe J k v.2.1 ∈ Submodule.span K (Set.range (augmented P J k).row) := by
  let S := Submodule.span K (Set.range (augmented P J k).row)
  have hs (x : X → K) (hx : x ∈ Submodule.span K (P : Set (X → K))) :
      probe J k x ∈ S := by
    induction hx using Submodule.span_induction with
    | mem x hx => exact Submodule.subset_span ⟨some ⟨x,hx⟩,rfl⟩
    | zero => rw [map_zero]; exact S.zero_mem
    | add x y _ _ hx hy => rw [map_add]; exact S.add_mem hx hy
    | smul c x _ hx => rw [map_smul]; exact S.smul_mem c hx
  have he : probe J k v.2.1 = probe J k (v.2.1 - v.1) + v.1 k • unitRow J := by
    funext a
    cases a with
    | none => simp [probe,unitRow]
    | some a => simp [probe,unitRow,h.zeroes v hv _ a.property]
  rw [he]
  exact S.add_mem (hs _ (h.residual _ hv)) (S.smul_mem _ (Submodule.subset_span ⟨none,rfl⟩))

theorem residual_eq {r : ℕ} (h : Stage A P J W) {v : Work K X L} (hv : v ∈ W) (k : X)
    (f : Fin r → Option ↥P) (c : Fin r → K)
    (hc : ∀ a, ∑ i, c i * augmented P J k (f i) a = probe J k v.2.1 a) :
    v.1 k = ∑ i, c i * flag (f i) := by
  let z : X → K := ∑ i, c i • original (f i)
  let S := Submodule.span K (P : Set (X → K))
  have hz : z ∈ S := by
    apply S.sum_mem
    intro i _
    apply S.smul_mem
    cases f i with
    | none => exact S.zero_mem
    | some x => exact Submodule.subset_span x.property
  have he : v.2.1 - v.1 = z := by
    apply sub_eq_zero.mp
    apply h.injective _ (S.sub_mem (h.residual _ hv) hz)
    intro i hi
    have hi' := hc (some ⟨i,hi⟩)
    simp only [aug_col,probe,LinearMap.coe_mk,AddHom.coe_mk] at hi'
    simp only [z,Pi.sub_apply,h.zeroes _ hv i hi,sub_zero,Finset.sum_apply,
      Pi.smul_apply,smul_eq_mul,hi',sub_self]
  have hr := hc none
  simp only [aug_last,mul_add,Finset.sum_add_distrib] at hr
  have hz' : ∑ i, c i * original (f i) k = z k := by
    simp only [z,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  rw [hz',← he,Pi.sub_apply] at hr
  have hh : v.2.1 k - v.1 k + ∑ i, c i * flag (f i) = v.2.1 k := hr
  exact add_left_cancel ((sub_add_cancel _ _).trans hh.symm)

theorem residual_coordinate {r : ℕ} (h : Stage A P J W) {v : Work K X L} (hv : v ∈ W)
    (k : X) (f : Fin r → Option ↥P) (hf : Function.Injective f) (c : Fin r → K)
    (hc : ∀ a, ∑ i, c i * augmented P J k (f i) a = probe J k v.2.1 a) :
    v.1 k = 0 ∨ ∃ i, v.1 k = c i := by
  rw [residual_eq h hv k f c hc]
  by_cases ht : ∃ i, f i = none
  · obtain ⟨i,hi⟩ := ht
    right
    refine ⟨i,?_⟩
    rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _) (fun j _ hj => ?_)]
    · simp [hi,flag]
    cases e : f j with
    | none => exact False.elim (hj (hf (e.trans hi.symm)))
    | some _ => simp [flag]
  left
  apply Finset.sum_eq_zero
  intro i _
  cases e : f i with
  | none => exact False.elim (ht ⟨i,e⟩)
  | some _ => simp [flag]

end TTOrder.Elimination
