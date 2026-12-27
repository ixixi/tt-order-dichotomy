module

public import TTOrder.Cost.FlatChars.Records

/-! Reading the same record on every entry of the spanning list gives
a coefficient list for a character. Default zero also agrees with
evaluation on the zero matrix when the position is out of range. -/

@[expose] public section
namespace TTOrder.FlatChars

open Characters Module
variable {K F : Type} [Field K] [Field F] {j : ℕ} {roots : K × K → List K}
  {A : Subalgebra F (Mat F j)}

def coeffs (xs : List (Prepare.Mat K j)) (z : Record K j) : List K := xs.map (read z)

theorem coeffs_eq (ψ : K →+* F) (xs : List (Prepare.Mat K j)) {χ : A →ₐ[F] F}
    {z : Record K j} (hz : ∀ Y : Prepare.Mat K j, ∀ a : A, a.val = ψ.mapMatrix Y →
      ψ (read z Y) = χ a) (i : Fin 2) (a : A)
    (ha : a.val = ψ.mapMatrix (xs.getD i.val 0)) :
    ψ ((coeffs xs z).getD i.val 0) = χ a := by
  by_cases hi : i.val < xs.length
  · simpa [coeffs,List.getD_eq_getElem?_getD,hi] using hz _ a ha
  have he : a = 0 := Subtype.ext (by simpa [List.getD_eq_getElem?_getD,hi] using ha)
  simp [coeffs,List.getD_eq_getElem?_getD,hi,he]

theorem coeffs_perm [DecidableEq K] (ψ : K →+* F) (h : Exact roots) (hc : Closed ψ)
    {xs : List (Prepare.Mat K j)} (hs : Prepare.space (xs.map ψ.mapMatrix) = A.toSubmodule)
    (ha : finrank F A = 2) :
    ∃ cs : (A →ₐ[F] F) → List K,
      ((records roots xs).map (coeffs xs)).Perm ((chars A ha).map cs) ∧
        ∀ χ, ∀ i : Fin 2, ∀ a : A, a.val = ψ.mapMatrix (xs.getD i.val 0) →
          ψ ((cs χ).getD i.val 0) = χ a := by
  obtain ⟨z,hz,he⟩ := records_perm ψ h hc hs ha
  refine ⟨coeffs xs ∘ z,?_,fun χ => coeffs_eq ψ xs (he χ)⟩
  simpa only [List.map_map] using hz.map (coeffs xs)

end TTOrder.FlatChars
