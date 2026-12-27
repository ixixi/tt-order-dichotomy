module

public import TTOrder.Algebra.Module.Restore

/-! Direction of change at nested cuts. The intermediate coordinates Z
move from the right to the left in a single fixed tensor. Restriction goes
backwards, from the later column space to the earlier one. -/

@[expose] public section
namespace TTOrder

open Module LinearMap Submodule

variable {K A M N Z : Type} [Field K] [CommRing A] [Algebra K A]
    [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]

/-- A family of intertwiners from a dual regular module into a regular one
cannot span the target in the square-zero case. -/
theorem no_backward_span {χ : A →ₐ[K] K} (hχ : SquareZeroPlane χ)
    (ρ : A →ₐ[K] End K M) (σ : A →ₐ[K] End K N)
    (hr : IsRegular ρ) (hd : IsDualRegular σ)
    (g : Z → N →ₗ[K] M) (hg : ∀ z a v, ρ a (g z v) = g z (σ a v)) :
    span K (Set.range fun p : Z × N => g p.1 p.2) ≠ ⊤ := by
  obtain ⟨e,he⟩ := hr
  let ψ := χ.toLinearMap ∘ₗ e.symm.toLinearMap
  have hker (z : Z) (v : N) : g z v ∈ ker ψ := by
    obtain ⟨a,ha,hχa,hv⟩ := dual_regular_annihilator σ hχ hd v
    let b := e.symm (g z v)
    have hab : a * b = 0 := by
      apply e.injective
      rw [← he,show e b = _ from e.apply_symm_apply _,hg,hv,map_zero,map_zero]
    obtain ⟨n,hn,hb⟩ := character_split χ b
    rw [hb,mul_add,hχ.2 a n hχa hn,add_zero,mul_smul_comm,mul_one] at hab
    exact (smul_eq_zero.mp hab).resolve_right ha
  intro hs
  have hle : span K (Set.range fun p : Z × N => g p.1 p.2) ≤ ker ψ := by
    apply span_le.mpr
    rintro _ ⟨⟨z,v⟩,rfl⟩
    exact hker z v
  rw [hs] at hle
  have hz := hle (show e 1 ∈ (⊤ : Submodule K M) from mem_top)
  change χ (e.symm (e 1)) = 0 at hz
  simp at hz

namespace Frozen

variable {X Y : Type} (f : X → Z → Y → Dual K A)

def earlier (x : X) (j : Z × Y) := f x j.1 j.2
def later (i : X × Z) (y : Y) := f i.1 i.2 y

noncomputable def fixMiddle (z : Z) :
    ((X × Z) → Dual K A) →ₗ[K] (X → Dual K A) :=
  LinearMap.funLeft K _ (fun x => (x,z))

theorem fixMiddle_mem (z : Z) (w : X × Z → Dual K A) (hw : w ∈ space (later f)) :
    fixMiddle z w ∈ space (earlier f) := by
  change w ∈ span K _ at hw
  induction hw using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨⟨v,y⟩,rfl⟩ := hx
    exact column_mem (earlier f) (z,y) v
  | zero => rw [map_zero]; exact (space _).zero_mem
  | add x y _ _ hx hy => rw [map_add]; exact (space _).add_mem hx hy
  | smul a x _ hx => rw [map_smul]; exact (space _).smul_mem a hx

noncomputable def backwards (z : Z) :
    space (later f) →ₗ[K] space (earlier f) :=
  (fixMiddle z).restrict (fixMiddle_mem f z)

theorem backwards_action (z : Z) (a : A) (w : space (later f)) :
    action (earlier f) a (backwards f z w) = backwards f z (action (later f) a w) := rfl

theorem backwards_span :
    span K (Set.range fun p : Z × space (later f) => backwards f p.1 p.2) = ⊤ := by
  apply state_span
  rintro ⟨z,y⟩ v
  exact subset_span ⟨(z,state (later f) y v),rfl⟩

end Frozen

open Frozen

/-- For any two nested cuts of the same tensor, even across intervening
cuts of larger rank, the change from regular to dual regular is impossible. -/
theorem one_switch {X Y : Type} (f : X → Z → Y → Dual K A)
    {χ : A →ₐ[K] K} (hχ : SquareZeroPlane χ)
    (hr : IsRegular (M := space (earlier f)) (action (earlier f))) :
    ¬ IsDualRegular (M := space (later f)) (action (later f)) :=
  fun hd => no_backward_span (M := space (earlier f)) (N := space (later f))
    hχ _ _ hr hd (backwards f) (backwards_action f) (backwards_span f)

/-- Once regular, every later faithful cut of rank at most three is
regular. The two fixed groups can be evaluated on any spanning families. -/
theorem regular_persists {X Y L R : Type} [Fintype X] [Fintype Z] [FiniteDimensional K A]
    (f : X → Z → Y → Dual K A) (hs : Separates (later f)) (ha : finrank K A = 3)
    {p : L → A} {q : R → A} (hp : span K (Set.range p) = ⊤) (hq : span K (Set.range q) = ⊤)
    (hr : IsRegular (M := space (earlier f)) (action (earlier f)))
    (hm : (matrix (later f) p q 1).rank ≤ 3) :
    IsRegular (M := space (later f)) (action (later f)) := by
  rw [rank_eq _ hp hq] at hm
  rcases faithful_classification (M := space (later f)) _ (action_faithful hs) (by omega) hm with h | h | h
  · omega
  · omega
  rcases h.2.2 with h | ⟨hd,χ,hχ⟩
  · exact h
  · exact (one_switch f hχ hr hd).elim

namespace Frozen

/-- A version with duplicate labels: a middle assignment can be patched
into either side, and patching a label into itself leaves it unchanged. -/
theorem matching_switch {X : Type} (f g : X → X → Dual K A) (patch : X → X → X)
    (hp : ∀ y, patch y y = y) (he : ∀ x y z, g (patch z x) y = f x (patch z y))
    {χ : A →ₐ[K] K} (hχ : SquareZeroPlane χ)
    (hr : IsRegular (M := space f) (action f)) :
    ¬ IsDualRegular (M := space g) (action g) := by
  let P (z : X) : (X → Dual K A) →ₗ[K] (X → Dual K A) := LinearMap.funLeft K _ (patch z)
  have eq (z y : X) (v : A) : P z (column g y v) = column f (patch z y) v := by
    funext x
    change dualRegularAction v (g (patch z x) y) = dualRegularAction v (f x (patch z y))
    rw [he]
  have mem (z : X) (u : X → Dual K A) (hu : u ∈ space g) : P z u ∈ space f := by
    change u ∈ span K _ at hu
    induction hu using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨⟨v,y⟩,rfl⟩ := hx
      rw [eq]
      exact column_mem f _ _
    | zero => rw [map_zero]; exact (space f).zero_mem
    | add x y _ _ hx hy => rw [map_add]; exact (space f).add_mem hx hy
    | smul a x _ hx => rw [map_smul]; exact (space f).smul_mem a hx
  let H (z : X) := (P z).restrict (mem z)
  intro hd
  apply no_backward_span (M := space f) (N := space g) hχ _ _ hr hd H (fun _ _ _ => rfl)
  apply state_span
  intro y v
  apply subset_span
  refine ⟨(y,state g y v),Subtype.ext ?_⟩
  exact (eq y y v).trans (by rw [hp]; rfl)

end Frozen

namespace Product.Placement

variable {I : Type} [Fintype I] [DecidableEq I] {n : I → ℕ}
  {T : Tensor K n} {C D Q Q' : Finset I} {k : ℕ} {F J : Finset (Finset I)}
  {S : Subalgebra K (Matrix (Fin k) (Fin k) K)} {p : Pivot T C D k}
  (w : Placement T C D k J Q) (v : Placement T C D k J Q')

private def middle (U : Finset I) (z x : Side n) : Side n :=
  (patch U z.1 x.1,fun i => if i ∈ U then z.2 i else x.2 i)

private theorem context_match (p : Pivot T C D k) (S : Subalgebra K (Matrix (Fin k) (Fin k) K))
    (hq : Q ⊆ Q') (he : w.allAxes = v.allAxes) (x y z : Side n) :
    p.context S Q' (v.background p) (middle (Q' \ Q) z x) y =
      p.context S Q (w.background p) x (middle (Q' \ Q) z y) := by
  let U := Q' \ Q
  have ea : patch Q' (middle U z x).1 y.1 = patch Q x.1 (middle U z y).1 := by
    funext i
    by_cases hi : i ∈ Q
    · simp [patch,middle,U,hi,hq hi]
    · by_cases hj : i ∈ Q' <;> simp [patch,middle,U,hi,hj]
  have eb : v.background p (middle U z x).2 y.2 = w.background p x.2 (middle U z y).2 := by
    unfold background
    rw [he]
    congr 2
    funext i
    by_cases hi : i ∈ Q
    · simp [splice,middle,U,hi,hq hi,rest]
    · by_cases hj : i ∈ Q' <;> simp [splice,middle,U,hi,hj,rest]
  unfold U at ea eb
  ext a
  simp only [Pivot.context,LinearMap.coe_mk,AddHom.coe_mk,ea,eb]

/-- Direction of change for concrete nested tensor cuts. The equality
of the sets held at their bases guarantees that the two column spaces
come from the same specialized tensor. -/
theorem nested_switch (h : UniformFamily p.V F J S) (hq : Q ⊆ Q')
    (he : w.allAxes = v.allAxes) :
    letI : CommRing S := h.commRing
    ∀ χ : S →ₐ[K] K, SquareZeroPlane χ →
      IsRegular (K := K) (A := S) (M := space (p.context S Q (w.background p)))
        (action (p.context S Q (w.background p))) →
      ¬ IsDualRegular (M := space (p.context S Q' (v.background p)))
        (action (p.context S Q' (v.background p))) := by
  let : CommRing S := h.commRing
  intro χ hχ
  refine matching_switch _ _ (middle (Q' \ Q)) ?_ (w.context_match v p S hq he) hχ
  intro y
  exact Prod.ext (by funext i; simp [patch,middle]) (by funext i; simp [middle])

/-- Once a cut in this common context is regular, every later cut of
specialized rank at most three is regular for a three-dimensional algebra. -/
theorem nested_regular (h : UniformFamily p.V F J S) (hq : Q ⊆ Q')
    (he : w.allAxes = v.allAxes) (ha : finrank K S = 3)
    (hc : cutRank T C ≤ k) (hd : cutRank T D ≤ k) (a : Coord n)
    (hl : v.left.xs.length = spanningSize (finrank K S))
    (hr : v.right.xs.length = spanningSize (finrank K S))
    (hm : (v.specialized p).rank ≤ 3) :
    letI : CommRing S := h.commRing
    IsRegular (K := K) (A := S) (M := space (p.context S Q (w.background p)))
      (action (p.context S Q (w.background p))) →
    IsRegular (K := K) (A := S) (M := space (p.context S Q' (v.background p)))
      (action (p.context S Q' (v.background p))) := by
  let : CommRing S := h.commRing
  intro hw
  have hf := p.context_faithful h Q' (v.background_base p) a
  have hdim := (v.dimension h hc hd a hl hr).trans_le hm
  rcases faithful_classification (K := K) (A := S) (M := space (p.context S Q' (v.background p)))
      _ hf (by omega) hdim with h₂ | h₂ | h₃
  · omega
  · omega
  rcases h₃.2.2 with h₀ | ⟨hu,χ,hχ⟩
  · exact h₀
  · exact (w.nested_switch v h hq he χ hχ hw hu).elim

end Product.Placement
end TTOrder
