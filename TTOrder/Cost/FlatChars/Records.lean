module

public import TTOrder.Cost.Characters.Records
public import TTOrder.Cost.Prepare.Matrix

/-! A two-dimensional matrix algebra spanned by matrices over the
coefficient field. If every quadratic root in the ambient field lies in
the coefficient field, all ambient characters can be listed there. -/

@[expose] public section
namespace TTOrder.FlatChars

open Characters Module
variable {K F : Type} [Field K] [Field F] {j : ℕ} {roots : K × K → List K}
  {A : Subalgebra F (Mat F j)}

def Closed (ψ : K →+* F) : Prop :=
  ∀ (c : K × K) (t : F), IsRoot (ψ c.1,ψ c.2) t → ∃ y : K, ψ y = t

theorem closed_id (K : Type) [Field K] : Closed (RingHom.id K) :=
  fun _ t _ => ⟨t,rfl⟩

variable (ψ : K →+* F)

theorem map_delta (p : Site j) (Y : Mat K j) :
    ψ (delta p Y) = delta p (ψ.mapMatrix Y) := by
  simp [delta,RingHom.mapMatrix_apply,Matrix.one_apply,apply_ite ψ]

theorem map_coord (p : Site j) (Z Y : Mat K j) :
    (ψ (coord p Z Y).1,ψ (coord p Z Y).2) =
      coord p (ψ.mapMatrix Z) (ψ.mapMatrix Y) := by
  simp only [coord,map_sub,map_mul,map_div₀,map_delta]
  rfl

theorem map_poly (p : Site j) (Z : Mat K j) :
    (ψ (poly p Z).1,ψ (poly p Z).2) = poly p (ψ.mapMatrix Z) := by
  rw [poly,map_coord,map_mul,poly]

theorem map_value (p : Site j) (Z : Mat K j) (t : K) (Y : Mat K j) :
    ψ (value p Z t Y) = value p (ψ.mapMatrix Z) (ψ t) (ψ.mapMatrix Y) := by
  rw [value,value,← map_coord,map_add,map_mul]

theorem map_root (p : Site j) (Z : Mat K j) (t : K) :
    IsRoot (poly p (ψ.mapMatrix Z)) (ψ t) ↔ IsRoot (poly p Z) t := by
  simp only [← map_poly,IsRoot,← map_mul,← map_add,ψ.injective.eq_iff]

theorem eval_perm (h : Exact roots) (hc : Closed ψ) (ha : finrank F A = 2)
    {p : Site j} {Z : Mat K j} (B : A) (hb : B.val = ψ.mapMatrix Z)
    (hz : delta p B.val ≠ 0) :
    ∃ t : (A →ₐ[F] F) → K,
      (roots (poly p Z)).Perm ((chars A ha).map t) ∧ ∀ χ, ψ (t χ) = χ B := by
  have hs (χ : A →ₐ[F] F) : ∃ t : K, ψ t = χ B := by
    refine hc (poly p Z) _ ?_
    rw [map_poly,← hb]
    exact isRoot ha hz χ
  choose t ht using hs
  have hi : Function.Injective t := by
    intro χ ξ he
    have hv : χ B = ξ B := by rw [← ht,← ht,he]
    apply AlgHom.ext
    intro Y
    rw [← value_eq ha hz χ Y,← value_eq ha hz ξ Y,hv]
  refine ⟨t,(List.perm_ext_iff_of_nodup (h.nodup _) ((nodup_chars A ha).map hi)).mpr ?_,ht⟩
  intro y
  rw [h.mem,List.mem_map,← map_root ψ,← hb]
  constructor
  · intro hy
    obtain ⟨χ,he,_⟩ := of_root ha hz hy
    exact ⟨χ,mem_chars A ha χ,ψ.injective ((ht χ).trans he)⟩
  · rintro ⟨χ,_,rfl⟩
    rw [ht]
    exact isRoot ha hz χ

variable [DecidableEq K]

theorem records_perm (h : Exact roots) (hc : Closed ψ) {xs : List (Prepare.Mat K j)}
    (hs : Prepare.space (xs.map ψ.mapMatrix) = A.toSubmodule) (ha : finrank F A = 2) :
    ∃ code : (A →ₐ[F] F) → Record K j,
      (records roots xs).Perm ((chars A ha).map code) ∧
      ∀ χ, ∀ Y : Prepare.Mat K j, ∀ a : A, a.val = ψ.mapMatrix Y →
        ψ (read (code χ) Y) = χ a := by
  obtain ⟨Z,hZ,p,hp⟩ := exists_site ha hs
  obtain ⟨Y,hy,rfl⟩ := List.mem_map.mp hZ
  rw [← map_delta] at hp
  have hm := (sites_iff (L := xs)).mpr ⟨hy,(map_ne_zero ψ).mp hp⟩
  obtain ⟨⟨W,q⟩,l,h₀⟩ := List.exists_cons_of_ne_nil (List.ne_nil_of_mem hm)
  have hq := (sites_iff (p := q) (Y := W) (L := xs)).mp (by rw [h₀]; exact List.mem_cons_self)
  have hw : ψ.mapMatrix W ∈ A.toSubmodule := by
    rw [← hs]
    exact Submodule.subset_span (List.mem_map_of_mem hq.1)
  let B : A := ⟨ψ.mapMatrix W,hw⟩
  have hz : delta q B.val ≠ 0 := by
    change delta q (ψ.mapMatrix W) ≠ 0
    rw [← map_delta]
    exact (map_ne_zero ψ).mpr hq.2
  obtain ⟨t,ht,he⟩ := eval_perm ψ h hc ha (Z := W) B rfl hz
  refine ⟨fun χ => ((W,q),t χ),?_,?_⟩
  · simpa [records,h₀,Function.comp_def] using ht.map fun y => ((W,q),y)
  intro χ X a hx
  change ψ (value q W (t χ) X) = χ a
  rw [map_value,he,← hx]
  exact value_eq ha hz χ a

end TTOrder.FlatChars
