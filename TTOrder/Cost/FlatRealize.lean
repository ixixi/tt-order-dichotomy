module

public import TTOrder.Cost.FlatRealize.Output

/-! Realize both size-three tests over the coefficient field. Endpoint
matrices after extension are written in the supplied basis. The rank
of every block matrix agrees with the abstract model in any basis. -/

@[expose] public section
namespace TTOrder.FlatRealize

open Module
open Prepare (Mat space)
open Auxiliary (Three)
variable {K F : Type} [Field K] [Field F] [DecidableEq K]
  {d j : ℕ} {n : Fin d → ℕ} {L R : Finset (Fin d)} {T : Tensor F n}
  {A : Subalgebra F (Mat F j)}
  (φ : K →+* F) (P : Product.Pivot T L R j)
  {M : Mat K j} {xs : List (Mat K j)}

theorem regular3_spec (hM : φ.mapMatrix M = P.minor)
    (hs : space (xs.map φ.mapMatrix) = A.toSubmodule)
    (hi : LinearIndependent F (xs.map φ.mapMatrix).get) (h3 : finrank F A = 3) :
    FlatAux.Realizes φ (regular3 j M xs) P (.regular h3) := by
  let w : Fin 3 → Mat K j := basisAt xs
  obtain ⟨b,p,hb,hp,hp',he⟩ := choose_basis φ hs hi h3 (fun p => encode (action p w M))
  let W (a : A) := LinearMap.toMatrix b b (Algebra.lmul F A a)
  let H := action p (φ.mapMatrix ∘ w) P.minor
  have hm : M.det ≠ 0 := by
    rw [← map_ne_zero_iff φ φ.injective,φ.map_det,hM]; exact P.det
  rw [regular3,he]
  refine ⟨W,by simp only [W,map_one,LinearMap.toMatrix_one],?_,H,action_eq p b hb hp' P.unit_det,encode_map φ _ H ?_⟩
  · intro U V _ _ f
    let g (u : U) (v : V) := Algebra.lmul F A (f u v)
    let b₀ := (finBasis F A).reindex (Fintype.equivFinOfCardEq
      (show Fintype.card (Fin (finrank F A)) = 3 by simp [h3]))
    exact Selection.equiv_rank b₀ b (LinearEquiv.refl F A) g g (fun _ _ _ => rfl)
  · intro X
    dsimp only [H]
    rw [action_map φ p w M hp hm,hM]

theorem plus2_spec {cs : List K} (hM : φ.mapMatrix M = P.minor)
    (hs : space (xs.map φ.mapMatrix) = A.toSubmodule)
    (hi : LinearIndependent F (xs.map φ.mapMatrix).get)
    (χ : A →ₐ[F] F) (h2 : finrank F A = 2)
    (hχ : ∀ i : Fin 2, ∀ a : A, a.val = φ.mapMatrix (xs.getD i.val 0) →
      φ (cs.getD i.val 0) = χ a) :
    FlatAux.Realizes φ (plus2 j M xs cs) P (.plus χ h2) := by
  let w : Fin 2 → Mat K j := basisAt xs
  let c : Fin 2 → K := fun i => cs.getD i.val 0
  obtain ⟨b,p,hb,hp,hp',he⟩ := choose_basis φ hs hi h2 (fun p => encode (plus p w M c))
  let e := (b.prod (Basis.singleton (Fin 1) F)).reindex index
  let f (a : A) := (Algebra.lmul F A a).prodMap (Algebra.lmul F F (χ a))
  let W (a : A) := LinearMap.toMatrix e e (f a)
  let H := plus p (φ.mapMatrix ∘ w) P.minor (χ ∘ b)
  have hm : M.det ≠ 0 := by
    rw [← map_ne_zero_iff φ φ.injective,φ.map_det,hM]; exact P.det
  have hc : φ ∘ c = χ ∘ b := funext fun i => hχ i (b i) (hb i)
  rw [plus2,he]
  refine ⟨W,by simp only [W,f,map_one,LinearMap.prodMap_one,LinearMap.toMatrix_one],?_,H,plus_eq p b hb hp' P.unit_det χ,
    encode_map φ _ H ?_⟩
  · intro U V _ _ h
    let g (u : U) (v : V) := f (h u v)
    let b₀ := ((finBasis F A).prod (Basis.singleton PUnit F)).reindex (Fintype.equivFinOfCardEq
      (show Fintype.card (Fin (finrank F A) ⊕ PUnit) = 3 by simp [h2]))
    exact Selection.equiv_rank b₀ e (LinearEquiv.refl F (A × F)) g g (fun _ _ _ => rfl)
  · intro X
    dsimp only [H]
    rw [plus_map φ p w M c hp hm,hM,hc]

end TTOrder.FlatRealize
