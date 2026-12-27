module

public import TTOrder.Algebra.Orbit
public import TTOrder.Minors

/-! The frozen groups are evaluated on spanning families of algebra
elements. The column space is realized inside functions valued in the
dual of the algebra, independently of the chosen spanning families. -/

@[expose] public section
namespace TTOrder.Frozen

open Module LinearMap Submodule
variable {K A X Y L R : Type} [Field K] [CommRing A] [Algebra K A]

noncomputable section

/-- The remaining indices x,y need not respect the original outside groups. -/
def matrix (f : X → Y → Dual K A) (p : L → A) (q : R → A) (a : A) :
    Matrix (L × X) (R × Y) K :=
  Matrix.of fun i j => f i.2 j.2 (p i.1 * a * q j.1)

def column (f : X → Y → Dual K A) (y : Y) : A →ₗ[K] (X → Dual K A) :=
  LinearMap.pi fun x => applyₗ (f x y) ∘ₗ dualRegularAction.toLinearMap

theorem column_apply (f : X → Y → Dual K A) (y : Y) (v : A) (x : X) (u : A) :
    column f y v x u = f x y (v * u) := rfl

def space (f : X → Y → Dual K A) : Submodule K (X → Dual K A) :=
  span K (Set.range fun j : A × Y => column f j.2 j.1)

theorem column_mem (f : X → Y → Dual K A) (y : Y) (v : A) : column f y v ∈ space f :=
  subset_span ⟨(v,y),rfl⟩

def state (f : X → Y → Dual K A) (y : Y) : A →ₗ[K] space f :=
  (column f y).codRestrict _ (column_mem f y)

theorem state_span (f : X → Y → Dual K A) (S : Submodule K (space f))
    (h : ∀ y v, state f y v ∈ S) : S = ⊤ := by
  apply eq_top_iff'.mpr
  rintro ⟨w,hw⟩
  change w ∈ span K _ at hw
  induction hw using Submodule.span_induction with
  | mem x hx => obtain ⟨⟨v,y⟩,rfl⟩ := hx; exact h y v
  | zero => exact S.zero_mem
  | add x y hx hy ex ey => exact S.add_mem ex ey
  | smul a x hx ex => exact S.smul_mem a ex

def translate (a : A) : End K (X → Dual K A) :=
  LinearMap.pi fun x => dualRegularAction a ∘ₗ proj x

theorem translate_mem (f : X → Y → Dual K A) (a : A)
    (w : X → Dual K A) (hw : w ∈ space f) : translate a w ∈ space f := by
  change w ∈ span K _ at hw
  induction hw using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨⟨v,y⟩,rfl⟩ := hx
    have he : translate a (column f y v) = column f y (v * a) := by
      ext x b
      change f x y (v * (a * b)) = f x y (v * a * b)
      rw [mul_assoc]
    rw [he]
    exact column_mem f y (v * a)
  | zero => rw [map_zero]; exact (space f).zero_mem
  | add x y _ _ ex ey => rw [map_add]; exact (space f).add_mem ex ey
  | smul c x _ ex => rw [map_smul]; exact (space f).smul_mem c ex

/-- Multiplication pulls the left argument back on the stable column space. -/
def action (f : X → Y → Dual K A) : A →ₐ[K] End K (space f) :=
  AlgHom.ofLinearMap {
    toFun a := (translate a).restrict (translate_mem f a)
    map_add' a b := by
      ext w x u
      change w.val x ((a+b)*u) = w.val x (a*u) + w.val x (b*u)
      rw [add_mul,map_add]
    map_smul' c a := by
      ext w x u
      change w.val x ((c • a)*u) = c * w.val x (a*u)
      rw [smul_mul_assoc,map_smul,smul_eq_mul] }
    (by
      ext w x u
      change w.val x (1*u) = w.val x u
      rw [one_mul])
    (by
      intro a b
      ext w x u
      change w.val x (a*b*u) = w.val x (b*(a*u))
      rw [mul_comm a b,mul_assoc])

theorem action_apply (f : X → Y → Dual K A) (a : A) (w : space f) (x : X) (u : A) :
    (action f a w).val x u = w.val x (a * u) := rfl

/-- The original outside rows and columns must distinguish algebra elements. -/
def Separates (f : X → Y → Dual K A) : Prop :=
  ∀ a b, (∀ x y, f x y a = f x y b) → a = b

theorem action_faithful {f : X → Y → Dual K A} (hs : Separates f) :
    Function.Injective (action f) := by
  intro a b he
  apply hs a b
  intro x y
  have h := congrArg (fun z : space f => z.val x 1) (LinearMap.congr_fun he (state f y 1))
  change f x y (1 * (a * 1)) = f x y (1 * (b * 1)) at h
  simpa using h

def read (f : X → Y → Dual K A) (p : L → A) : space f →ₗ[K] (L × X → K) :=
  LinearMap.pi fun i => applyₗ (p i.1) ∘ₗ proj i.2 ∘ₗ (space f).subtype

theorem read_injective (f : X → Y → Dual K A) {p : L → A}
    (hp : span K (Set.range p) = ⊤) : Function.Injective (read f p) := by
  intro u v h
  exact Subtype.ext (funext fun x => LinearMap.ext_on_range hp fun l => congrFun h (l,x))

def inputs (f : X → Y → Dual K A) (q : R → A) (j : R × Y) : space f :=
  state f j.2 (q j.1)

theorem inputs_span (f : X → Y → Dual K A) {q : R → A}
    (hq : span K (Set.range q) = ⊤) : span K (Set.range (inputs f q)) = ⊤ := by
  apply state_span
  intro y v
  let S := span K (Set.range (inputs f q))
  change v ∈ S.comap (state f y)
  have h : span K (Set.range q) ≤ S.comap (state f y) := by
    refine span_le.mpr ?_
    rintro _ ⟨r,rfl⟩
    exact subset_span ⟨(r,y),rfl⟩
  rw [hq] at h
  exact h (mem_top)

theorem matrix_apply (f : X → Y → Dual K A) (p : L → A) (q : R → A)
    (a : A) (i : L × X) (j : R × Y) :
    matrix f p q a i j = read f p (action f a (inputs f q j)) i := by
  change f _ _ (p i.1 * a * q j.1) = f _ _ (q j.1 * (a * p i.1))
  rw [mul_comm (p i.1),mul_comm _ (q j.1)]

theorem rank_eq (f : X → Y → Dual K A) {p : L → A} {q : R → A}
    (hp : span K (Set.range p) = ⊤) (hq : span K (Set.range q) = ⊤) :
    (matrix f p q 1).rank = finrank K (space f) := by
  have h : LinearMap.range (read f p) = span K (Set.range (matrix f p q 1).col) := by
    rw [LinearMap.range_eq_map,← inputs_span f hq,Submodule.map_span,← Set.range_comp]
    congr 2
    funext j i
    simp [Matrix.col_apply,matrix_apply]
  rw [← Matrix.finrank_span_range_col,← h]
  exact (LinearEquiv.ofInjective _ (read_injective f hp)).finrank_eq.symm

end
end TTOrder.Frozen
