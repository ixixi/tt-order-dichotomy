module

public import Mathlib.LinearAlgebra.Matrix.Rank

/-! Dimension bounds for a commutative algebra acting faithfully on a vector space.
The orbit argument works over arbitrary fields, including finite ones. -/

@[expose] public section
namespace TTOrder
open Module LinearMap

variable {K A M : Type*} [Field K] [CommRing A] [Algebra K A]
  [AddCommGroup M] [Module K M] (ρ : A →ₐ[K] Module.End K M)

/-- Evaluation of the action at one vector. Its image is the cyclic submodule
viewed as a vector subspace. -/
def orbitMap (x : M) : A →ₗ[K] M := applyₗ x ∘ₗ ρ.toLinearMap

@[simp] theorem orbitMap_apply (x : M) (a : A) : orbitMap ρ x a = ρ a x := rfl

theorem mem_orbit (x : M) : x ∈ range (orbitMap ρ x) :=
  ⟨1, by simp⟩

theorem orbit_le_of_mem {x y : M} (h : x ∈ range (orbitMap ρ y)) :
    range (orbitMap ρ x) ≤ range (orbitMap ρ y) := by
  obtain ⟨a, rfl⟩ := h
  rintro _ ⟨b, rfl⟩
  exact ⟨b * a, by simp⟩

theorem acts_zero_on_orbit {x y : M} {a : A} (ha : a ∈ ker (orbitMap ρ x))
    (hy : y ∈ range (orbitMap ρ x)) : ρ a y = 0 := by
  obtain ⟨b, rfl⟩ := hy
  change ρ a x = 0 at ha
  change ρ a (ρ b x) = 0
  rw [← mul_apply_eq_comp, ← map_mul, mul_comm, map_mul, mul_apply_eq_comp, ha, map_zero]

section Bound
variable [FiniteDimensional K M]

/-- A maximum-dimensional orbit exists even if the field is infinite. -/
theorem exists_max_orbit :
    ∃ x : M, ∀ y : M, finrank K (range (orbitMap ρ y)) ≤ finrank K (range (orbitMap ρ x)) := by
  classical
  let P (n : ℕ) := ∃ y : M, finrank K (range (orbitMap ρ y)) = n
  obtain ⟨x, hx⟩ := Nat.findGreatest_spec (P := P)
    (range (orbitMap ρ 0)).finrank_le ⟨0, rfl⟩
  exact ⟨x, fun y => hx.symm ▸ Nat.le_findGreatest (P := P)
    (range (orbitMap ρ y)).finrank_le ⟨y, rfl⟩⟩

/-- If I kills a vector x of maximal orbit dimension, Iy is strictly smaller
than Ay for y outside Ax. Indeed y = i y would put both x and y in A(x+y). -/
theorem ann_image_lt {x : M}
    (hx : ∀ y : M, finrank K (range (orbitMap ρ y)) ≤ finrank K (range (orbitMap ρ x)))
    (y : M) (hy : y ∉ range (orbitMap ρ x)) :
    range ((orbitMap ρ y).domRestrict (ker (orbitMap ρ x))) < range (orbitMap ρ y) := by
  refine lt_of_le_not_ge ?_ ?_
  · rintro _ ⟨i, rfl⟩
    exact ⟨i.val, rfl⟩
  · intro h
    obtain ⟨i, hi⟩ := h (mem_orbit ρ y)
    have hi' : ρ i.val x = 0 := i.property
    change ρ i.val y = y at hi
    have hy' : y ∈ range (orbitMap ρ (x + y)) := ⟨i.val, by simp [hi, hi']⟩
    have hx' : x ∈ range (orbitMap ρ (x + y)) := by
      simpa using (range (orbitMap ρ (x + y))).sub_mem (mem_orbit ρ (x + y)) hy'
    apply hy
    rw [Submodule.eq_of_le_of_finrank_le (orbit_le_of_mem ρ hx') (hx _)]
    exact hy'

theorem ann_image_bound {x : M}
    (hx : ∀ y : M, finrank K (range (orbitMap ρ y)) ≤ finrank K (range (orbitMap ρ x)))
    (y : M) (hy : y ∉ range (orbitMap ρ x)) :
    finrank K (range ((orbitMap ρ y).domRestrict (ker (orbitMap ρ x)))) ≤
      finrank K (range (orbitMap ρ x)) - 1 := by
  have hlt := ann_image_lt ρ hx y hy
  exact Nat.le_sub_one_of_lt ((Submodule.finrank_lt_finrank_of_lt hlt).trans_le (hx y))

/-- The Schur–Jacobson bound, retaining the dimension of the largest orbit.
The annihilator embeds into the product of its images on a complementary basis. -/
theorem orbit_bound (hρ : Function.Injective ρ) {x : M}
    (hx : ∀ y : M, finrank K (range (orbitMap ρ y)) ≤ finrank K (range (orbitMap ρ x))) :
    let p := finrank K (range (orbitMap ρ x))
    finrank K A ≤ p + (p - 1) * (finrank K M - p) := by
  let : FiniteDimensional K A := FiniteDimensional.of_injective ρ.toLinearMap hρ
  let U := range (orbitMap ρ x)
  let I := ker (orbitMap ρ x)
  obtain ⟨V, hV⟩ := U.exists_isCompl
  let e := finBasis K V
  let f (j : Fin (finrank K V)) := (orbitMap ρ (e j : M)).domRestrict I
  let F : I →ₗ[K] (∀ j, range (f j)) := LinearMap.pi fun j => (f j).rangeRestrict
  have hF : Function.Injective F := by
    intro a b hab
    have hv : (ρ a.val).domRestrict V = (ρ b.val).domRestrict V :=
      e.ext fun j => congrArg Subtype.val (congrFun hab j)
    apply Subtype.ext
    apply hρ
    ext z
    have hz : z ∈ U ⊔ V := by rw [hV.sup_eq_top]; exact Submodule.mem_top
    obtain ⟨u, hu, v, hv', rfl⟩ := Submodule.mem_sup.mp hz
    rw [map_add, map_add, acts_zero_on_orbit ρ a.property hu, acts_zero_on_orbit ρ b.property hu]
    exact congrArg (0 + ·) (LinearMap.congr_fun hv ⟨v, hv'⟩)
  have hd : finrank K U + finrank K V = finrank K M :=
    Submodule.finrank_add_eq_of_isCompl hV
  have hI : finrank K I ≤ (finrank K U - 1) * (finrank K M - finrank K U) := by
    calc
      _ ≤ finrank K (∀ j, range (f j)) := finrank_le_finrank_of_injective hF
      _ = ∑ j, finrank K (range (f j)) := finrank_pi_fintype K
      _ ≤ ∑ _j : Fin (finrank K V), (finrank K U - 1) := by
        apply Finset.sum_le_sum
        intro j _
        apply ann_image_bound ρ hx
        intro hu
        have he := Submodule.disjoint_def.mp hV.disjoint _ hu (e j).property
        exact e.ne_zero j (Subtype.ext he)
      _ = _ := by simp [← hd, Nat.mul_comm]
  exact (finrank_range_add_finrank_ker (orbitMap ρ x)).symm.trans_le
    (Nat.add_le_add_left hI _)

/-- A faithful representation of size at most three bounds the algebra dimension
by its own size. -/
theorem small_faithful (hρ : Function.Injective ρ) (hm : finrank K M ≤ 3) :
    finrank K A ≤ finrank K M := by
  obtain ⟨x, hx⟩ := exists_max_orbit ρ
  have h := orbit_bound ρ hρ hx
  have hp := (range (orbitMap ρ x)).finrank_le
  set p := finrank K (range (orbitMap ρ x))
  have : p = 0 ∨ p = 1 ∨ p = 2 ∨ p = 3 := by omega
  rcases this with he | he | he | he <;> simp [he] at h <;> omega

/-- A faithful representation of size at most four bounds the algebra dimension
by five. -/
theorem faithful_le_five (hρ : Function.Injective ρ) (hm : finrank K M ≤ 4) :
    finrank K A ≤ 5 := by
  obtain ⟨x, hx⟩ := exists_max_orbit ρ
  have h := orbit_bound ρ hρ hx
  have hp := (range (orbitMap ρ x)).finrank_le
  set p := finrank K (range (orbitMap ρ x))
  have : p = 0 ∨ p = 1 ∨ p = 2 ∨ p = 3 ∨ p = 4 := by omega
  rcases this with he | he | he | he | he <;> simp [he] at h <;> omega

end Bound

/-- An isomorphism with the regular module, respecting each element of A. -/
def IsRegular : Prop :=
  ∃ e : A ≃ₗ[K] M, ∀ a b : A, ρ a (e b) = e (a * b)

/-- An isomorphism with the transpose of the regular action. -/
def IsDualRegular : Prop :=
  ∃ e : M ≃ₗ[K] Dual K A, ∀ (a : A) (z : M) (b : A), e (ρ a z) b = e z (a * b)

/-- The direct sum of the regular action and a fixed character. -/
def IsRegularPlus (χ : A →ₐ[K] K) : Prop :=
  ∃ e : (A × K) ≃ₗ[K] M, ∀ (a b : A) (r : K), ρ a (e (b, r)) = e (a * b, χ a * r)

section Classification

open Submodule

/-- A line invariant under A carries a character with values in the base field. -/
private theorem character_of_invariant {w : M} (hw : w ≠ 0)
    (h : ∀ a, ρ a w ∈ K ∙ w) :
    ∃ χ : A →ₐ[K] K, ∀ a : A, ρ a w = χ a • w := by
  let l : K →ₗ[K] M := (LinearMap.id : K →ₗ[K] K).smulRight w
  obtain ⟨g, hg⟩ := l.exists_leftInverse_of_injective
    (ker_eq_bot.mpr (smul_left_injective K hw))
  let φ := g ∘ₗ orbitMap ρ w
  have hφ (a : A) : ρ a w = φ a • w := by
    obtain ⟨r, hr⟩ := mem_span_singleton.mp (h a)
    have hgr : g (r • w) = r := LinearMap.congr_fun hg r
    change ρ a w = g (ρ a w) • w
    rw [← hr, hgr]
  have h1 : φ 1 = 1 := (smul_left_inj hw).mp (by rw [← hφ]; simp)
  have hm (a b : A) : φ (a * b) = φ a * φ b := by
    apply (smul_left_inj hw).mp
    rw [← hφ, map_mul, mul_apply_eq_comp, hφ b, map_smul, hφ a, mul_comm, mul_smul]
  exact ⟨AlgHom.ofLinearMap φ h1 hm, hφ⟩

/-- A two-dimensional algebra has at most two characters. -/
theorem two_character_bound (ha : finrank K A = 2) :
    Finite (A →ₐ[K] K) ∧ Nat.card (A →ₐ[K] K) ≤ 2 := by
  let : FiniteDimensional K A := finite_of_finrank_pos (by omega)
  have h := linearIndependent_algHom_toLinearMap K A K
  let : Finite (A →ₐ[K] K) := h.finite
  let : Fintype (A →ₐ[K] K) := Fintype.ofFinite _
  refine ⟨h.finite, ?_⟩
  rw [Nat.card_eq_fintype_card]
  exact h.fintype_card_le_finrank.trans_eq (Subspace.dual_finrank_eq.trans ha)

/-- Dual evaluation at a functional on M. -/
def dualOrbitMap (f : Dual K M) : M →ₗ[K] Dual K A :=
  (LinearMap.llcomp K A M K f) ∘ₗ ρ.toLinearMap.flip

@[simp] theorem dualOrbitMap_apply (f : Dual K M) (z : M) (a : A) :
    dualOrbitMap ρ f z a = f (ρ a z) := rfl

theorem dualOrbitMap_action (f : Dual K M) (a : A) (z : M) (b : A) :
    dualOrbitMap ρ f (ρ a z) b = dualOrbitMap ρ f z (a * b) := by
  simp [mul_comm a b]

variable [FiniteDimensional K M]

/-- A functional vanishing on x but nonzero on w separates the vectors
of a two-dimensional orbit by its translates. -/
private theorem separate_plane {x w : M} (hp : finrank K (range (orbitMap ρ x)) = 2)
    (hw : w ∈ range (orbitMap ρ x)) (hwx : w ∉ K ∙ x) :
    ∃ f : Dual K M, f w ≠ 0 ∧
      ∀ z ∈ range (orbitMap ρ x), dualOrbitMap ρ f z = 0 → z = 0 := by
  obtain ⟨f, hfw, hfx⟩ := Submodule.exists_le_ker_of_notMem hwx
  have hx : x ≠ 0 := by
    intro h
    obtain ⟨a, ha⟩ := hw
    apply hfw
    rw [← ha, orbitMap_apply, h, map_zero, map_zero]
  let U := range (orbitMap ρ x)
  have hlt : U ⊓ ker f < U :=
    lt_of_le_not_ge inf_le_left fun h => hfw ((h hw).2)
  have he : K ∙ x = U ⊓ ker f := by
    apply eq_of_le_of_finrank_le (le_inf ((span_singleton_le_iff_mem _ _).mpr (mem_orbit ρ x)) hfx)
    rw [finrank_span_singleton hx]
    exact Nat.le_of_lt_succ ((finrank_lt_finrank_of_lt hlt).trans_eq hp)
  refine ⟨f, hfw, ?_⟩
  intro z hz h
  have hz' : z ∈ K ∙ x := by
    rw [he]
    exact ⟨hz, mem_ker.mpr (by simpa using LinearMap.congr_fun h 1)⟩
  obtain ⟨t, rfl⟩ := mem_span_singleton.mp hz'
  obtain ⟨a, ha⟩ := hw
  have ht : t * f w = 0 := by
    rw [← ha]
    simpa using LinearMap.congr_fun h a
  rw [(mul_eq_zero.mp ht).resolve_right hfw, zero_smul]

private theorem orbit_nontrivial (hρ : Function.Injective ρ) (ha : 2 ≤ finrank K A)
    {x : M} (hx : ∀ y : M,
      finrank K (range (orbitMap ρ y)) ≤ finrank K (range (orbitMap ρ x))) :
    2 ≤ finrank K (range (orbitMap ρ x)) := by
  have h := orbit_bound ρ hρ hx
  set p := finrank K (range (orbitMap ρ x))
  by_contra! hp
  have : p = 0 ∨ p = 1 := by omega
  rcases this with he | he <;> simp [he] at h <;> omega

private theorem regular_of_max (hρ : Function.Injective ρ) {x : M}
    (hp : finrank K (range (orbitMap ρ x)) = finrank K M)
    (ha : finrank K A = finrank K M) : IsRegular ρ := by
  let : FiniteDimensional K A := FiniteDimensional.of_injective ρ.toLinearMap hρ
  have hs := range_eq_top.mp (eq_top_of_finrank_eq hp)
  have hi := (injective_iff_surjective_of_finrank_eq_finrank ha).mpr hs
  exact ⟨LinearEquiv.ofBijective (orbitMap ρ x) ⟨hi, hs⟩, fun a b => by
    change ρ a (ρ b x) = ρ (a * b) x
    simp⟩

/-- In size two a faithful action of a two-dimensional algebra is regular. -/
theorem faithful_two_regular (hρ : Function.Injective ρ)
    (ha : finrank K A = 2) (hm : finrank K M = 2) : IsRegular ρ := by
  obtain ⟨x, hx⟩ := exists_max_orbit ρ
  have hp := orbit_nontrivial ρ hρ ha.ge hx
  have hp' := (range (orbitMap ρ x)).finrank_le
  exact regular_of_max ρ hρ (x := x) (by omega) (by omega)

/-- In size three a faithful action of a two-dimensional algebra is the sum
of the regular action and a character, with no field extension required. -/
theorem faithful_two_plus (hρ : Function.Injective ρ)
    (ha : finrank K A = 2) (hm : finrank K M = 3) :
    ∃ χ : A →ₐ[K] K, IsRegularPlus ρ χ := by
  let : FiniteDimensional K A := FiniteDimensional.of_injective ρ.toLinearMap hρ
  obtain ⟨x, hx⟩ := exists_max_orbit ρ
  let U := range (orbitMap ρ x)
  have hp : finrank K U = 2 :=
    le_antisymm ((orbitMap ρ x).finrank_range_le.trans_eq ha) (orbit_nontrivial ρ hρ ha.ge hx)
  have hi : Function.Injective (orbitMap ρ x) := by
    apply ker_eq_bot.mp
    apply Submodule.finrank_eq_zero.mp
    have hd := (orbitMap ρ x).finrank_range_add_finrank_ker
    change finrank K U + _ = _ at hd
    omega
  have hne : x ≠ 0 := by
    intro h
    have hz : orbitMap ρ x = 0 := by ext; simp [h]
    unfold U at hp
    rw [hz, range_zero, finrank_bot] at hp
    omega
  have hw : ¬ U ≤ K ∙ x := fun h => by
    have := finrank_mono h
    rw [hp, finrank_span_singleton hne] at this
    omega
  obtain ⟨w, hw, hw'⟩ := Set.not_subset.mp hw
  obtain ⟨f, _, hf⟩ := separate_plane ρ hp hw hw'
  let D := dualOrbitMap ρ f
  have hd : 0 < finrank K (ker D) := by
    have h := D.finrank_range_add_finrank_ker
    have hl := (range D).finrank_le
    rw [Subspace.dual_finrank_eq, ha] at hl
    omega
  let : Nontrivial (ker D) := finrank_pos_iff.mp hd
  obtain ⟨z, hz⟩ := exists_ne (0 : ker D)
  let y := z.val
  have hy : y ≠ 0 := fun h => hz (Subtype.ext h)
  have hDy : D y = 0 := z.property
  have hdisj : Disjoint U (ker D) := disjoint_def.mpr hf
  have he : K ∙ y = ker D := by
    apply eq_of_le_of_finrank_le ((span_singleton_le_iff_mem _ _).mpr (mem_ker.mpr hDy))
    rw [finrank_span_singleton hy]
    have h := finrank_sup_add_finrank_inf_eq U (ker D)
    rw [hdisj.eq_bot, finrank_bot, hp] at h
    have := (U ⊔ ker D).finrank_le
    omega
  obtain ⟨χ, hχ⟩ := character_of_invariant ρ hy (by
    intro a
    rw [he]
    apply mem_ker.mpr
    ext b
    exact (dualOrbitMap_action ρ f a y b).trans (LinearMap.congr_fun hDy (a * b)))
  let e := (orbitMap ρ x).coprod ((LinearMap.id : K →ₗ[K] K).smulRight y)
  have hinj : Function.Injective e := by
    apply ker_eq_bot.mp
    apply ker_eq_bot'.mpr
    rintro ⟨a, t⟩ h
    change orbitMap ρ x a + t • y = 0 at h
    have hz' : orbitMap ρ x a = 0 := by
      apply disjoint_def.mp hdisj _ (mem_range_self _ _)
      rw [eq_neg_of_add_eq_zero_left h]
      exact (ker D).neg_mem ((ker D).smul_mem _ (mem_ker.mpr hDy))
    rw [hz', zero_add] at h
    exact Prod.ext (hi (hz'.trans (map_zero _).symm)) ((smul_eq_zero.mp h).resolve_right hy)
  have hs : Function.Surjective e :=
    (injective_iff_surjective_of_finrank_eq_finrank (by rw [finrank_prod, ha, finrank_self, hm])).mp
      hinj
  refine ⟨χ, LinearEquiv.ofBijective e ⟨hinj, hs⟩, ?_⟩
  intro a b r
  change ρ a (ρ b x + r • y) = ρ (a * b) x + (χ a * r) • y
  rw [map_add, map_smul, hχ, map_mul, mul_apply_eq_comp, mul_comm (χ a), mul_smul]

/-- For a largest orbit of dimension two in size three, a nonzero element i
of its annihilator has the orbit as kernel and a line inside it as image.
This image is never the line through the cyclic generator. -/
private theorem annihilator_line (hρ : Function.Injective ρ) {x : M} {i : A}
    (hx : ∀ y : M, finrank K (range (orbitMap ρ y)) ≤ finrank K (range (orbitMap ρ x)))
    (hp : finrank K (range (orbitMap ρ x)) = 2) (hm : finrank K M = 3)
    (hi : i ∈ ker (orbitMap ρ x)) (hi' : i ≠ 0) :
    ∃ w : M, w ≠ 0 ∧ w ∈ range (orbitMap ρ x) ∧ w ∉ K ∙ x ∧
      ker (ρ i) = range (orbitMap ρ x) ∧ range (ρ i) = K ∙ w ∧
      (∀ a, ρ a w ∈ K ∙ w) := by
  have hn : ρ i ≠ 0 := fun h => hi' (hρ (h.trans (map_zero _).symm))
  have hr : range (ρ i) ≠ ⊥ := fun h => hn (range_eq_bot.mp h)
  have hk : range (orbitMap ρ x) ≤ ker (ρ i) :=
    fun _ hy => mem_ker.mpr (acts_zero_on_orbit ρ hi hy)
  have hn' : finrank K (range (ρ i)) ≠ 0 := mt Submodule.finrank_eq_zero.mp hr
  have hd := (ρ i).finrank_range_add_finrank_ker
  have hk' := finrank_mono hk
  have hker : ker (ρ i) = range (orbitMap ρ x) :=
    (eq_of_le_of_finrank_le hk (by omega)).symm
  let : Nontrivial (range (ρ i)) := Submodule.nontrivial_iff_ne_bot.mpr hr
  obtain ⟨z, hz⟩ := exists_ne (0 : range (ρ i))
  let w := z.val
  have hw : w ≠ 0 := fun h => hz (Subtype.ext h)
  have he : range (ρ i) = K ∙ w := by
    symm
    apply eq_of_le_of_finrank_le ((span_singleton_le_iff_mem _ _).mpr z.property)
    rw [finrank_span_singleton hw]
    omega
  have hw' (a : A) : ρ a w ∈ K ∙ w := by
    rw [← he]
    obtain ⟨y, hy⟩ := z.property
    exact ⟨ρ a y, by change ρ i (ρ a y) = ρ a z.val; rw [← hy]; simp [← mul_apply_eq_comp,
      ← map_mul, mul_comm i a]⟩
  have hsub : range (orbitMap ρ w) ≤ K ∙ w := by
    rintro _ ⟨a, rfl⟩
    exact hw' a
  have hmem : w ∈ range (orbitMap ρ x) := by
    by_contra h
    have hlt := finrank_lt_finrank_of_lt (ann_image_lt ρ hx w h)
    have hl := finrank_mono hsub
    rw [finrank_span_singleton hw] at hl
    have hzero := Submodule.finrank_eq_zero.mp (Nat.eq_zero_of_le_zero
      (Nat.le_of_lt_succ (hlt.trans_le hl)))
    apply h
    rw [← hker]
    have hz' : ρ i w ∈ range ((orbitMap ρ w).domRestrict (ker (orbitMap ρ x))) :=
      ⟨⟨i, hi⟩, rfl⟩
    rw [hzero] at hz'
    exact mem_ker.mpr hz'
  refine ⟨w, hw, hmem, ?_, hker, he, hw'⟩
  intro hwx
  obtain ⟨t, ht⟩ := mem_span_singleton.mp hwx
  have ht' : t ≠ 0 := by intro h; rw [h, zero_smul] at ht; exact hw ht.symm
  have hl : x ∈ range (orbitMap ρ w) := by
    rw [← ht]
    exact ⟨t⁻¹ • (1 : A), by simp [inv_smul_smul₀ ht']⟩
  have hh := finrank_mono ((orbit_le_of_mem ρ hl).trans hsub)
  rw [hp, finrank_span_singleton hw] at hh
  omega

/-- The kernel of this character is a two-dimensional square-zero ideal.
The inclusion of the scalars supplies the complementary line. -/
def SquareZeroPlane (χ : A →ₐ[K] K) : Prop :=
  finrank K (ker χ.toLinearMap) = 2 ∧ ∀ a b : A, χ a = 0 → χ b = 0 → a * b = 0

/-- A character splits off the scalars. -/
theorem character_split (χ : A →ₐ[K] K) (a : A) :
    ∃ n ∈ ker χ.toLinearMap, a = χ a • (1 : A) + n := by
  refine ⟨a - χ a • (1 : A), mem_ker.mpr ?_, by simp⟩
  simp

/-- In the noncyclic case the elements killing the invariant line take
all their values on that line, so their pairwise products vanish. -/
private theorem square_zero_of_line (hρ : Function.Injective ρ)
    {x w : M} {i : A} (ha : finrank K A = 3) (hm : finrank K M = 3)
    (hx : ∀ y : M, finrank K (range (orbitMap ρ y)) ≤ finrank K (range (orbitMap ρ x)))
    (hp : finrank K (range (orbitMap ρ x)) = 2)
    (hw : w ≠ 0) (hwU : w ∈ range (orbitMap ρ x))
    (hker : ker (ρ i) = range (orbitMap ρ x)) (he : range (ρ i) = K ∙ w)
    (χ : A →ₐ[K] K) (hχ : ∀ a : A, ρ a w = χ a • w) :
    SquareZeroPlane χ := by
  let : FiniteDimensional K A := FiniteDimensional.of_injective ρ.toLinearMap hρ
  constructor
  · have hs : Function.Surjective χ.toLinearMap := fun t => ⟨t • (1 : A), by simp⟩
    have hd := χ.toLinearMap.finrank_range_add_finrank_ker
    rw [range_eq_top.mpr hs, finrank_top, finrank_self, ha] at hd
    omega
  let U := range (orbitMap ρ x)
  have hout (a : A) (ha' : χ a = 0) (z : M) (hz : z ∉ U) : ρ a z ∈ K ∙ w := by
    have hiz : ρ i z ≠ 0 := by
      intro h
      apply hz
      change z ∈ range (orbitMap ρ x)
      rw [← hker, mem_ker]
      exact h
    have hline : K ∙ ρ i z = K ∙ w := by
      apply eq_of_le_of_finrank_le
      · rw [← he]
        exact (span_singleton_le_iff_mem _ _).mpr (mem_range_self _ _)
      · rw [finrank_span_singleton hw, finrank_span_singleton hiz]
    let V := range (orbitMap ρ z)
    have hlt : V ⊓ U < V :=
      lt_of_le_not_ge inf_le_left fun h => hz (h (mem_orbit ρ z)).2
    have hmeet : K ∙ w = V ⊓ U := by
      apply eq_of_le_of_finrank_le
      · refine le_inf ?_ ((span_singleton_le_iff_mem _ _).mpr hwU)
        rw [← hline]
        exact (span_singleton_le_iff_mem _ _).mpr ⟨i, rfl⟩
      · rw [finrank_span_singleton hw]
        exact Nat.le_of_lt_succ ((finrank_lt_finrank_of_lt hlt).trans_le
          ((hx z).trans_eq hp))
    rw [hmeet]
    refine ⟨⟨a, rfl⟩, ?_⟩
    change ρ a z ∈ range (orbitMap ρ x)
    rw [← hker, mem_ker, ← mul_apply_eq_comp, ← map_mul, mul_comm i, map_mul, mul_apply_eq_comp]
    have hz' : ρ i z ∈ K ∙ w := he ▸ mem_range_self (ρ i) z
    obtain ⟨t, ht⟩ := mem_span_singleton.mp hz'
    rw [← ht, map_smul, hχ, ha', zero_smul, smul_zero]
  have hval (a : A) (ha' : χ a = 0) (z : M) : ρ a z ∈ K ∙ w := by
    by_cases hz : z ∈ U
    · obtain ⟨y, hy⟩ := U.exists_of_finrank_lt (hp.trans_lt (by omega))
      have hy' : y ∉ U := by simpa using hy 1 one_ne_zero
      have hzy : z + y ∉ U := by
        intro h
        apply hy'
        simpa using U.sub_mem h hz
      simpa using (K ∙ w).sub_mem (hout a ha' _ hzy) (hout a ha' _ hy')
    · exact hout a ha' z hz
  intro a b ha' hb'
  apply hρ
  ext z
  obtain ⟨t, ht⟩ := mem_span_singleton.mp (hval b hb' z)
  rw [map_mul, mul_apply_eq_comp, ← ht, map_smul, hχ, ha', zero_smul, smul_zero, map_zero,
    LinearMap.zero_apply]

/-- A faithful three-dimensional representation of a three-dimensional
commutative algebra is regular, or is dual regular with a square-zero plane. -/
theorem faithful_three (hρ : Function.Injective ρ)
    (ha : finrank K A = 3) (hm : finrank K M = 3) :
    IsRegular ρ ∨ (IsDualRegular ρ ∧ ∃ χ : A →ₐ[K] K, SquareZeroPlane χ) := by
  let : FiniteDimensional K A := FiniteDimensional.of_injective ρ.toLinearMap hρ
  obtain ⟨x, hx⟩ := exists_max_orbit ρ
  have hp := orbit_nontrivial ρ hρ (by omega) hx
  have hp' := (range (orbitMap ρ x)).finrank_le
  by_cases hmax : finrank K (range (orbitMap ρ x)) = finrank K M
  · exact Or.inl (regular_of_max ρ hρ hmax (by omega))
  have hp2 : finrank K (range (orbitMap ρ x)) = 2 := by omega
  have hi : 0 < finrank K (ker (orbitMap ρ x)) := by
    have hd := (orbitMap ρ x).finrank_range_add_finrank_ker
    omega
  let : Nontrivial (ker (orbitMap ρ x)) := finrank_pos_iff.mp hi
  obtain ⟨i, hi'⟩ := exists_ne (0 : ker (orbitMap ρ x))
  obtain ⟨w, hw, hwU, hwx, hker, he, hw'⟩ :=
    annihilator_line ρ hρ hx hp2 hm i.property (fun h => hi' (Subtype.ext h))
  obtain ⟨χ, hχ⟩ := character_of_invariant ρ hw hw'
  refine Or.inr ⟨?_, χ, square_zero_of_line ρ hρ ha hm hx hp2 hw hwU hker he χ hχ⟩
  obtain ⟨f, hfw, hf⟩ := separate_plane ρ hp2 hwU hwx
  have hinj : Function.Injective (dualOrbitMap ρ f) := by
    apply ker_eq_bot.mp
    apply ker_eq_bot'.mpr
    intro z hz
    apply hf z _ hz
    rw [← hker, mem_ker]
    have hz' : ρ i.val z ∈ K ∙ w := he ▸ mem_range_self (ρ i.val) z
    obtain ⟨t, ht⟩ := mem_span_singleton.mp hz'
    have hzero : f (ρ i.val z) = 0 := LinearMap.congr_fun hz i.val
    rw [← ht, map_smul, smul_eq_mul] at hzero
    rw [← ht, (mul_eq_zero.mp hzero).resolve_right hfw, zero_smul]
  have hs : Function.Surjective (dualOrbitMap ρ f) :=
    (injective_iff_surjective_of_finrank_eq_finrank
      (hm.trans (Subspace.dual_finrank_eq.trans ha).symm)).mp hinj
  exact ⟨LinearEquiv.ofBijective _ ⟨hinj, hs⟩, dualOrbitMap_action ρ f⟩

end Classification

section Models

/-- The transpose of multiplication gives an algebra action because A commutes. -/
noncomputable def dualRegularAction : A →ₐ[K] Module.End K (Dual K A) :=
  AlgHom.ofLinearMap (Dual.transpose ∘ₗ (Algebra.lmul K A).toLinearMap)
    (by ext f b; change f (1 * b) = f b; rw [one_mul])
    (by
      intro a b
      ext f c
      change f (a * b * c) = f (b * (a * c))
      rw [mul_comm a b, mul_assoc])

@[simp] theorem dualRegularAction_apply (a : A) (f : Dual K A) (b : A) :
    dualRegularAction a f b = f (a * b) := rfl

theorem regular_model : Function.Injective (Algebra.lmul K A) ∧ IsRegular (Algebra.lmul K A) :=
  ⟨Algebra.lmul_injective, LinearEquiv.refl K A, fun _ _ => rfl⟩

theorem dual_regular_model :
    Function.Injective (dualRegularAction (K := K) (A := A)) ∧
      IsDualRegular (dualRegularAction (K := K) (A := A)) := by
  refine ⟨?_, LinearEquiv.refl K (Dual K A), fun _ _ _ => rfl⟩
  intro a b hab
  by_contra h
  have hne : a - b ∉ (⊥ : Submodule K A) := by simpa [sub_eq_zero] using h
  obtain ⟨f, hf, _⟩ := Submodule.exists_le_ker_of_notMem hne
  have he := LinearMap.congr_fun (LinearMap.congr_fun hab f) 1
  apply hf
  rw [map_sub, sub_eq_zero]
  simpa using he

/-- Multiplication on A together with a character on the second summand. -/
noncomputable def regularPlusAction (χ : A →ₐ[K] K) : A →ₐ[K] Module.End K (A × K) :=
  AlgHom.ofLinearMap (LinearMap.prodMapLinear K A K A K K ∘ₗ
    (Algebra.lmul K A).toLinearMap.prod ((Algebra.lmul K K).toLinearMap ∘ₗ χ.toLinearMap))
    (by
      apply LinearMap.ext
      rintro ⟨b, r⟩
      apply Prod.ext
      · change 1 * b = b
        exact one_mul b
      · change χ 1 * r = r
        simp)
    (by
      intro a b
      apply LinearMap.ext
      rintro ⟨c, r⟩
      apply Prod.ext
      · change a * b * c = a * (b * c)
        exact mul_assoc _ _ _
      · change χ (a * b) * r = χ a * (χ b * r)
        rw [map_mul, mul_assoc])

@[simp] theorem regularPlusAction_apply (χ : A →ₐ[K] K) (a b : A) (r : K) :
    regularPlusAction χ a (b, r) = (a * b, χ a * r) := rfl

theorem regular_plus_model (χ : A →ₐ[K] K) :
    Function.Injective (regularPlusAction χ) ∧ IsRegularPlus (regularPlusAction χ) χ := by
  refine ⟨?_, LinearEquiv.refl K _, fun _ _ _ => rfl⟩
  intro a b hab
  simpa using congrArg Prod.fst (LinearMap.congr_fun hab (1, 0))

/-- The extra one-dimensional summand can be recovered from the ranks of
individual operators. A nonzero character value adds exactly one direction
outside the image of the regular summand. -/
private theorem regular_plus_rank [FiniteDimensional K M]
    {χ : A →ₐ[K] K} (hχ : IsRegularPlus ρ χ) (a : A) :
    χ a = 0 ↔ finrank K (range (ρ a)) = finrank K (range (Algebra.lmul K A a)) := by
  obtain ⟨e, he⟩ := hχ
  let g := e.toLinearMap ∘ₗ LinearMap.inl K A K
  have hg : Function.Injective g := fun _ _ h => congrArg Prod.fst (e.injective h)
  let U := (range (Algebra.lmul K A a)).map g
  have hd : finrank K U = finrank K (range (Algebra.lmul K A a)) :=
    (Submodule.equivMapOfInjective g hg _).finrank_eq.symm
  have hle : U ≤ range (ρ a) := by
    rintro _ ⟨_, ⟨b, rfl⟩, rfl⟩
    exact ⟨e (b, 0), by rw [he, mul_zero]; rfl⟩
  rw [← hd]
  constructor
  · intro ha
    have hr : range (ρ a) ≤ U := by
      rintro _ ⟨z, rfl⟩
      obtain ⟨⟨b, r⟩, rfl⟩ := e.surjective z
      rw [he, ha, zero_mul]
      exact ⟨a * b, ⟨b, rfl⟩, rfl⟩
    rw [le_antisymm hr hle]
  · intro h
    have hmem : ρ a (e (0, 1)) ∈ U := by
      rw [Submodule.eq_of_le_of_finrank_le hle h.le]
      exact mem_range_self _ _
    rw [he, mul_one] at hmem
    obtain ⟨b, _, hb⟩ := hmem
    exact congrArg Prod.snd (e.injective hb).symm

/-- The character in a regular-plus-character decomposition is unique. -/
theorem regular_plus_character_unique [FiniteDimensional K M]
    {χ ψ : A →ₐ[K] K} (hχ : IsRegularPlus ρ χ) (hψ : IsRegularPlus ρ ψ) : χ = ψ := by
  ext a
  have h : ψ (a - χ a • (1 : A)) = 0 :=
    (regular_plus_rank ρ hψ _).mpr ((regular_plus_rank ρ hχ _).mp (by simp))
  exact (show ψ a = χ a by simpa [sub_eq_zero] using h).symm

/-- In the transpose representation with square-zero plane, every vector
has a nonzero annihilator in that plane. -/
theorem dual_regular_annihilator {χ : A →ₐ[K] K} (hχ : SquareZeroPlane χ)
    (hd : IsDualRegular ρ) (z : M) :
    ∃ a : A, a ≠ 0 ∧ χ a = 0 ∧ ρ a z = 0 := by
  obtain ⟨e, he⟩ := hd
  let N := ker χ.toLinearMap
  have h2 : finrank K N = 2 := hχ.1
  let : FiniteDimensional K N := finite_of_finrank_pos (by omega)
  let f := (e z).domRestrict N
  have hn : 0 < finrank K (ker f) := by
    have h := f.finrank_range_add_finrank_ker
    have hl := (range f).finrank_le
    rw [finrank_self] at hl
    omega
  let : Nontrivial (ker f) := finrank_pos_iff.mp hn
  obtain ⟨a, ha⟩ := exists_ne (0 : ker f)
  have hfa : e z a.val.val = 0 := a.property
  refine ⟨a.val.val, fun h => ha (Subtype.ext (Subtype.ext h)), a.val.property, ?_⟩
  apply e.injective
  ext b
  rw [he, map_zero, LinearMap.zero_apply]
  obtain ⟨n, hn, hbn⟩ := character_split χ b
  rw [hbn, mul_add, hχ.2 _ _ a.val.property hn, add_zero, mul_smul_comm, mul_one, map_smul,
    hfa, smul_zero]

/-- Regular and transposed regular representations are distinct in the
square-zero case. -/
theorem regular_not_dual {χ : A →ₐ[K] K} (hχ : SquareZeroPlane χ)
    (hr : IsRegular ρ) : ¬ IsDualRegular ρ := by
  obtain ⟨e, he⟩ := hr
  intro hd
  obtain ⟨a, ha, _, hz⟩ := dual_regular_annihilator ρ hχ hd (e 1)
  apply ha
  apply e.injective
  rw [he, mul_one] at hz
  exact hz.trans (map_zero _).symm

end Models

/-- Complete list for faithful actions of size at most three of a commutative
algebra of dimension at least two. All intertwining conditions use the
original algebra, with no reidentification of its elements. -/
theorem faithful_classification [FiniteDimensional K M] (hρ : Function.Injective ρ)
    (ha : 2 ≤ finrank K A) (hm : finrank K M ≤ 3) :
    (finrank K A = 2 ∧ finrank K M = 2 ∧ IsRegular ρ) ∨
    (finrank K A = 2 ∧ finrank K M = 3 ∧ ∃ χ : A →ₐ[K] K, IsRegularPlus ρ χ) ∨
    (finrank K A = 3 ∧ finrank K M = 3 ∧
      (IsRegular ρ ∨ (IsDualRegular ρ ∧ ∃ χ : A →ₐ[K] K, SquareZeroPlane χ))) := by
  have hs := small_faithful ρ hρ hm
  by_cases h2 : finrank K M = 2
  · have ha2 : finrank K A = 2 := by omega
    exact Or.inl ⟨ha2, h2, faithful_two_regular ρ hρ ha2 h2⟩
  have h3 : finrank K M = 3 := by omega
  right
  by_cases ha2 : finrank K A = 2
  · exact Or.inl ⟨ha2, h3, faithful_two_plus ρ hρ ha2 h3⟩
  have ha3 : finrank K A = 3 := by omega
  exact Or.inr ⟨ha3, h3, faithful_three ρ hρ ha3 h3⟩

/-- Specialization to a commuting subalgebra of square matrices. -/
theorem matrix_subalgebra_bound {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : Subalgebra K (Matrix ι ι K))
    (hc : ∀ a ∈ S, ∀ b ∈ S, Commute a b)
    (hn : Fintype.card ι ≤ 4) :
    finrank K S ≤ 5 ∧ (Fintype.card ι ≤ 3 → finrank K S ≤ Fintype.card ι) := by
  let : CommRing S := { (inferInstance : Ring S) with
    mul_comm := fun a b => Subtype.ext (hc a a.property b b.property).eq }
  let e := Matrix.toLinAlgEquiv (Pi.basisFun K ι)
  let σ := e.toAlgHom.comp S.val
  have hσ : Function.Injective σ := fun _ _ h => Subtype.ext (e.injective h)
  rw [← finrank_pi K] at hn ⊢
  exact ⟨faithful_le_five σ hσ hn, small_faithful σ hσ⟩

end TTOrder
