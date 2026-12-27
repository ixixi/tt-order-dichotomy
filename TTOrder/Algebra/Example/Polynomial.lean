module

public import TTOrder.Algebra.Example.Algebra

/-! The four-bit strings index monomials in x,y,w,t. All identities
are in the square-zero algebra over an arbitrary field. -/

@[expose] public section
namespace TTOrder.SwitchExample

open Module TrivSqZeroExt

abbrev Word := Bool × Bool × Bool × Bool

/-- Index of a basis coefficient, with none for the zero coefficient. -/
def letter : Word → Option Label
  | (false,false,false,false) => some 0
  | (true,true,false,false) | (false,false,true,true) => some 1
  | (true,false,true,false) | (true,false,false,true)
  | (false,true,true,false) | (false,true,false,true) => some 2
  | _ => none

variable (K : Type) [Field K]

noncomputable def coeff (s : Word) : A K :=
  match letter s with
  | none => 0
  | some i => basis K i

def term (a : K) (i : Bool) := if i then a else 1

/-- Multilinear coefficient polynomial, with each exponent independently
zero or one. -/
theorem polynomial (x y w t : K) :
    (∑ i : Bool, ∑ j : Bool, ∑ k : Bool, ∑ l : Bool,
      (term K x i * term K y j * term K w k * term K t l) • coeff K (i,j,k,l)) =
      1 + (x*y + w*t) • u K + ((x+y)*(w+t)) • v K := by
  simp only [Fintype.sum_bool]
  simp [term,coeff,letter,add_mul,mul_add,add_smul]
  ac_rfl

def mult (c : Option Label) (j : Label) : Option Label :=
  if j = 0 then c else if c = some 0 then some j else none

private theorem nil_mul (i j : Label) (hi : i ≠ 0) (hj : j ≠ 0) :
    basis K i * basis K j = 0 := by
  have h : ∀ s : Label, s ≠ 0 → s = 1 ∨ s = 2 := by decide
  rcases h i hi with rfl | rfl <;> rcases h j hj with rfl | rfl <;>
    simp only [basis_one,basis_two,u,v,inr_mul_inr]

/-- The support test used below follows from the multiplication law,
including the vanishing of every product of two radical elements. -/
theorem entry (s : Word) (i j : Label) :
    reg K (coeff K s) i j = if mult (letter s) j = some i then 1 else 0 := by
  change (basis K).dualBasis i (coeff K s * basis K j) = _
  unfold coeff
  cases letter s with
  | none => simp [mult]
  | some c =>
    change (basis K).dualBasis i (basis K c * basis K j) = _
    by_cases hj : j = 0
    · rw [hj,basis_zero,mul_one,Basis.dualBasis_apply_self]; simp [mult]
    by_cases hc : c = 0
    · rw [hc,basis_zero,one_mul,Basis.dualBasis_apply_self]; simp [mult,hj]
    · rw [nil_mul K c j hc hj]
      simp [mult,hj,hc]

/-- The extra axis selects the functional at which the total product is evaluated. -/
noncomputable def mixed (s : Word) (l r f : Label) : K :=
  (basis K).dualBasis f (basis K l * coeff K s * basis K r)

theorem mixed_swap (s : Word) (l r f : Label) : mixed K s l r f = mixed K s r l f := by
  unfold mixed
  congr 1
  ac_rfl

theorem mixed_unit (s : Word) (l f : Label) : mixed K s l 0 f = dual K (coeff K s) l f := by
  unfold mixed
  rw [basis_zero,mul_one,mul_comm]
  rfl

/-- On the side carrying both r and f, an extra nonunit basis element
either repeats the scalar functional or gives an all-zero column. -/
theorem mixed_nonunit (s : Word) (l r f : Label) (hr : r ≠ 0) :
    mixed K s l r f = if r = f then dual K (coeff K s) l 0 else 0 := by
  have e (a : A K) : a * basis K r = ((basis K).dualBasis 0 a) • basis K r := by
    have h : a ∈ Submodule.span K (Set.range (basis K)) := by rw [Basis.span_eq]; exact Submodule.mem_top
    induction h using Submodule.span_induction with
    | zero => simp
    | add a b _ _ ha hb => rw [add_mul,ha,hb,map_add,add_smul]
    | smul c i _ h => rw [map_smul,smul_eq_mul,mul_smul,Algebra.smul_def c i, mul_assoc, h, ← Algebra.smul_def]
    | mem x hx =>
      obtain ⟨i,rfl⟩ := hx
      rw [Basis.dualBasis_apply_self]
      by_cases hi : i = 0
      · rw [ite_eq_left hi,hi,basis_zero,one_mul,one_smul]
      · rw [ite_eq_right hi,nil_mul K i r hi hr,zero_smul]
  rw [← mixed_unit, mixed, mixed, basis_zero,mul_one,e,map_smul,
    Basis.dualBasis_apply_self]
  split <;> simp

end TTOrder.SwitchExample
