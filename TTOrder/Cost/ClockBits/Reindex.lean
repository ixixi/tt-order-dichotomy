module

public import TTOrder.Cost.Encoding.Order

/-! Renaming axes by input positions preserves every cut, so the canonical
decoder and the original train give the same order decision. -/

@[expose] public section
namespace TTOrder.Encoding

variable {I J K : Type} {n : I → ℕ} {m : J → ℕ}
    [DecidableEq I] [DecidableEq J] [Field K]

/-- Index the rows and columns of the flattening by their original names. -/
theorem cutRank_reindex (e : J ≃ I) (h : ∀ j, m j = n (e j))
    {U : Tensor K m} {T : Tensor K n} (ht : ∀ x, U (reindex e h x) = T x)
    (S : Finset J) :
    cutRank U S = cutRank T (S.image e) := by
  have hs (j : J) : j ∈ S ↔ e j ∈ S.image e :=
    ⟨fun hj => Finset.mem_image_of_mem _ hj,fun hx => by
      obtain ⟨k,hk,he⟩ := Finset.mem_image.mp hx
      exact e.injective he ▸ hk⟩
  let a := e.subtypeEquiv (p := fun j => j ∈ S) (q := fun i => i ∈ S.image e) hs
  let b := e.subtypeEquiv (p := fun j => j ∉ S) (q := fun i => i ∉ S.image e)
    (fun j => not_congr (hs j))
  let row := Equiv.piCongr (W := fun j => Fin (m j.val)) (Z := fun i => Fin (n i.val))
    a (fun j => finCongr (h j))
  let col := Equiv.piCongr (W := fun j => Fin (m j.val)) (Z := fun i => Fin (n i.val))
    b (fun j => finCongr (h j))
  have hm : flatten T (S.image e) = (flatten U S).submatrix row.symm col.symm := by
    ext x y
    simp only [flatten, Matrix.of_apply, Matrix.submatrix_apply]
    rw [← ht]
    congr 1
    funext j
    dsimp only [reindex]
    by_cases hj : j ∈ S
    · rw [dite_eq_left hj, dite_eq_left ((hs j).mp hj)]
      rfl
    · rw [dite_eq_right hj, dite_eq_right (mt (hs j).mpr hj)]
      rfl
  unfold cutRank
  rw [hm, Matrix.rank_submatrix]

variable [Fintype I] [Fintype J]

theorem fits_reindex (e : J ≃ I) (h : ∀ j, m j = n (e j))
    {U : Tensor K m} {T : Tensor K n} (ht : ∀ x, U (reindex e h x) = T x)
    (b : ℕ) (w : List J) :
    Fits U b w ↔ Fits T b (w.map e) := by
  have hall : w.toFinset.image e = Finset.univ ↔ w.toFinset = Finset.univ := by
    refine ⟨fun hw => ?_, fun hw => hw.symm ▸ Finset.image_univ_of_surjective e.surjective⟩
    apply Finset.eq_univ_of_forall
    intro j
    have hj : e j ∈ w.toFinset.image e := hw.symm ▸ Finset.mem_univ _
    obtain ⟨k,hk,he⟩ := Finset.mem_image.mp hj
    exact e.injective he ▸ hk
  have hd : (w.map e).Nodup ↔ w.Nodup := ⟨List.Nodup.of_map _, List.Nodup.map e.injective⟩
  simp only [Fits, hd, hall, List.length_map, ← List.map_take, List.toFinset_map,
    cutRank_reindex e h ht]

theorem hasOrder_reindex (e : J ≃ I) (h : ∀ j, m j = n (e j))
    {U : Tensor K m} {T : Tensor K n} (ht : ∀ x, U (reindex e h x) = T x)
    (b : ℕ) :
    HasOrder U b ↔ HasOrder T b := by
  refine ⟨?_,?_⟩
  · rintro ⟨w,hw⟩
    exact ⟨_,(fits_reindex e h ht b w).mp hw⟩
  rintro ⟨w,hw⟩
  exact ⟨_,(fits_reindex e h ht b (w.map e.symm)).mpr (by simpa [List.map_map])⟩

variable {c : Code K}

/-- Reject malformed input. A valid input is accepted if its decoded
tensor has an order within the specified bound. -/
def Accepts (r : Reader c) (b : ℕ) (s : Bits) : Prop :=
  ∃ X, Input.decode r s = some X ∧ HasOrder X.eval b

theorem accepts_iff_of_decode (r : Reader c) {s : Bits} {X : Input K}
    (hx : Input.decode r s = some X) (b : ℕ) :
    Accepts r b s ↔ HasOrder X.eval b := by
  simp [Accepts, hx]

theorem accepts_encode (r : Reader c) {w : List I} (C : Train K n w 1)
    (hw : w ≠ []) (hd : w.Nodup) (ha : w.toFinset = Finset.univ)
    (hn : ∀ i, 0 < n i) (hb : ∀ t ≤ w.length, 0 < C.bond t) (b : ℕ) :
    Accepts r b (encode c C) ↔ HasOrder C.eval b := by
  obtain ⟨_,e,h,_,hx,_,ht⟩ := decode_order r C hw hd ha hn hb
  exact (accepts_iff_of_decode r hx b).trans (hasOrder_reindex e h ht b)

end TTOrder.Encoding
