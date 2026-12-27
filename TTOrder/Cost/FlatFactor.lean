module

public import TTOrder.Cost.FlatFactor.Decode

/-! The actual output of the contraction is connected after scalar
extension. It preserves the existence of an order and transports each
solution by the same list of original axis names. -/

@[expose] public section
namespace TTOrder.FlatFactor

open Encoding
variable {I J K L : Type} [Field K] [Field L] [Infinite L] {c : Code K}
  {r : Reader c} {X : Input K} {C : Finset (Fin X.d)} {s : Bits} {a : Coord X.n}
  {d : ℕ} {n : Fin d → ℕ}

theorem connected_reindex [DecidableEq I] [DecidableEq J] [Fintype I] [Fintype J]
    {m : J → ℕ} {n : I → ℕ} {U : Tensor L m} {T : Tensor L n}
    (e : J ≃ I) (h : ∀ j, m j = n (e j)) (he : ∀ x, U (reindex e h x) = T x)
    (ht : T ≠ 0) (hc : ∀ i j, SameComponent T i j) :
    U ≠ 0 ∧ ∀ i j, SameComponent U i j := by
  have hu : U ≠ 0 := by
    intro hz
    apply ht
    funext x
    rw [← he,hz]; rfl
  refine ⟨hu,?_⟩
  intro i j
  by_contra hj
  let S := component U i
  have hi : i ∈ S := mem_component.mpr (.inl rfl)
  have hn : j ∉ S := fun hx => hj (mem_component.mp hx)
  have h₀ : cutRank U S = 1 := component_rank hu (component_mem _ i)
  rw [cutRank_reindex e h he] at h₀
  have h₁ : Disjoint (S.image e) {e j} := by
    apply Finset.disjoint_singleton_right.mpr
    intro hj'
    obtain ⟨k,hk,hkj⟩ := Finset.mem_image.mp hj'
    exact hn (e.injective hkj ▸ hk)
  have h₂ := partialRank_sound T
    (Finset.singleton_subset_iff.mpr (Finset.mem_image_of_mem e hi)) h₁
  have hp := (hc (e i) (e j)).resolve_left (fun he => hj (.inl (e.injective he)))
  exact (by decide : ¬2 ≤ 1) (hp.trans (h₂.trans_eq h₀))

def restore (axes w : List ℕ) := w.map fun i => axes.getD i 0

theorem restore_eq {C : Finset (Fin d)} {k : ℕ} (e : Fin k ≃ ↥C)
    (ho : (List.finRange k).map (fun i => (e i).val) = names C) (w : List (Fin k)) :
    ((w.map e).map Subtype.val).map Fin.val =
      restore ((names C).map Fin.val) (w.map Fin.val) := by
  rw [restore,← ho]
  simp only [List.map_map,Function.comp_def]
  apply List.map_congr_left
  intro i _
  simp [List.getD_eq_getElem?_getD]

def ConnectedInstance (r : Reader c) (φ : K →+* L) (T : Tensor L n)
    (C : Finset (Fin d)) (s : Bits) : Prop :=
  ∃ Y : Input K, Input.decode r s = some Y ∧
    let U := fun x => φ (Y.eval x)
    U ≠ 0 ∧ (∀ i j, SameComponent U i j) ∧ ∀ b, 1 ≤ b →
      (HasOrder U b ↔ Reach (cutRank T) b ∅ C) ∧
      ∀ w, Fits U b w → ∃ v, Walk (cutRank T) b ∅ C v ∧
        v.map Fin.val = restore ((names C).map Fin.val) (w.map Fin.val)

theorem Reencoded.connected (he : Reencoded r X a C s)
    (φ : K →+* L) (ha : X.eval a ≠ 0)
    (hc : C ∈ components (fun x => φ (X.eval x))) :
    ConnectedInstance r φ (fun x => φ (X.eval x)) C s := by
  obtain ⟨Y,e,h,hy,ho,hx⟩ := he
  let T := fun x => φ (X.eval x)
  let U := fun x => φ (Y.eval x)
  have ht : T a ≠ 0 := (map_ne_zero φ).mpr ha
  have hr := (component_rank (ne_zero_of_entry ht) hc).le
  have he (x : Coord (fun i : ↥C => X.n i)) :
      U (reindex e h x) = factorOn T a C x := congrArg φ (hx x)
  obtain ⟨hn,hc'⟩ := connected_reindex e h he (factorOn_ne_zero ht C)
    (factorOn_single ht hc)
  refine ⟨Y,hy,hn,hc',fun b hb => ⟨(hasOrder_reindex e h he b).trans
    (factorOn_hasOrder_iff ht hr hb),?_⟩⟩
  intro w hw
  have hwalk := (walk_univ_iff _ hb).mpr ((fits_reindex e h he b w).mp hw)
  exact ⟨_,(factorOn_walk_iff ht hr _).mp hwalk,restore_eq e ho w⟩

end TTOrder.FlatFactor
