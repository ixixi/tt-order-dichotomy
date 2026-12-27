module

public import TTOrder.Cost.FlatRealize.Action

/-! Write nine endpoint entries in row-major order per channel.
Search over finitely many choices of coordinates in the fixed matrix
order. A singular list produces an empty output. -/

@[expose] public section
namespace TTOrder.FlatRealize

open Module
open Prepare (Mat space)
variable {K F : Type} [Field K] [Field F] {j r : ℕ}

def unit (i : Fin (j*j)) : Mat K j :=
  Matrix.single (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2 1

def encode (H : Mat K j →ₗ[K] Mat K 3) : FlatAux.Output K :=
  (List.finRange (j*j)).map fun i =>
    (List.finRange (3*3)).map fun k =>
      H (unit i) (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2

theorem encode_eq (H : Mat K j →ₗ[K] Mat K 3) (i : Fin (j*j)) (u v : Fin 3) :
    FlatAux.coef (encode H) i.val u.val v.val = H (unit i) u v := by
  have hv : (finProdFinEquiv (u,v)).val = u.val*3+v.val := by
    simp [finProdFinEquiv,Nat.mul_comm,Nat.add_comm]
  rw [FlatAux.coef,← hv]
  simp [encode,List.getD_eq_getElem?_getD]

theorem encode_map (φ : K →+* F) (H : Mat K j →ₗ[K] Mat K 3) (G : Mat F j →ₗ[F] Mat F 3)
    (h : ∀ X, φ.mapMatrix (H X) = G (φ.mapMatrix X)) (i : Fin (j*j)) (u v : Fin 3) :
    φ (FlatAux.coef (encode H) i.val u.val v.val) = G (unit i) u v := by
  rw [encode_eq]
  change φ.mapMatrix (H (unit i)) u v = _
  rw [h,show φ.mapMatrix (unit i) = unit i by
    rw [unit,RingHom.mapMatrix_apply,Matrix.map_single,map_one]; rfl]

variable [DecidableEq K]

noncomputable def choose (b : Fin r → Mat K j) (f : Chart j r → FlatAux.Output K) :
    List (Chart j r) → FlatAux.Output K
  | [] => []
  | p::ps => if (table p b).det = 0 then choose b f ps else f p

theorem choose_eq (b : Fin r → Mat K j) (f : Chart j r → FlatAux.Output K)
    (ps : List (Chart j r)) (h : ∃ p ∈ ps, (table p b).det ≠ 0) :
    ∃ p, (table p b).det ≠ 0 ∧ choose b f ps = f p := by
  induction ps with
  | nil => simp at h
  | cons p ps ih =>
    rw [choose]
    split
    next he =>
      apply ih
      obtain ⟨q,hq,hq'⟩ := h
      rcases List.mem_cons.mp hq with rfl|hq
      · contradiction
      exact ⟨q,hq,hq'⟩
    next he => exact ⟨p,he,rfl⟩

noncomputable def charts (j r : ℕ) := (Finset.univ : Finset (Chart j r)).toList

noncomputable def regular3 (j : ℕ) (M : Mat K j) (xs : List (Mat K j)) : FlatAux.Output K :=
  choose (basisAt xs) (fun p => encode (action p (basisAt xs) M)) (charts j 3)

noncomputable def plus2 (j : ℕ) (M : Mat K j) (xs : List (Mat K j)) (cs : List K) : FlatAux.Output K :=
  choose (basisAt xs) (fun p => encode (plus p (basisAt xs) M (fun i => cs.getD i.val 0))) (charts j 2)

variable {A : Subalgebra F (Mat F j)} (φ : K →+* F)

theorem choose_basis [Nonempty (Fin r)] {xs : List (Mat K j)}
    (hs : space (xs.map φ.mapMatrix) = A.toSubmodule)
    (hi : LinearIndependent F (xs.map φ.mapMatrix).get) (hr : finrank F A = r)
    (f : Chart j r → FlatAux.Output K) :
    let w := basisAt (r := r) xs
    ∃ (b : Basis (Fin r) F A) (p : Chart j r), (∀ i, (b i).val = φ.mapMatrix (w i)) ∧
      (table p w).det ≠ 0 ∧ (table p (φ.mapMatrix ∘ w)).det ≠ 0 ∧
      choose w f (charts j r) = f p := by
  intro w
  obtain ⟨b,hb⟩ := basis_of_list φ hs hi hr
  have he : A.val.toLinearMap ∘ b = φ.mapMatrix ∘ w := funext hb
  have hlin : LinearIndependent F (φ.mapMatrix ∘ w) := by
    rw [← he]
    exact b.linearIndependent.map' _ (LinearMap.ker_eq_bot.mpr (fun _ _ h => Subtype.ext h))
  have hdet (p : Chart j r) : (table p (φ.mapMatrix ∘ w)).det ≠ 0 ↔ (table p w).det ≠ 0 := by
    rw [table_map,← φ.map_det,map_ne_zero_iff φ φ.injective]
  obtain ⟨p,hp⟩ := exists_chart _ hlin
  obtain ⟨q,hq,hq'⟩ := choose_eq w f (charts j r) ⟨p,by simp [charts],(hdet p).mp hp⟩
  exact ⟨b,q,hb,hq,(hdet q).mpr hq,hq'⟩

end TTOrder.FlatRealize
