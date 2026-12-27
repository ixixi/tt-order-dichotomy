module

public import TTOrder.Cost.FlatChannels.Sweep

/-! Compression is also applied at the left boundary, including an
empty train. The empty block computes the normalization matrix. -/

@[expose] public section
namespace TTOrder.FlatChannels

open RawBasis Encoding Height Submodule
open Prepare (Mat Data carry unpack normalized)

variable {K : Type} [Field K] {j p d N : ℕ} {n : Fin d → ℕ} {w : List (Fin d)}
  {L R B : Finset (Fin d)} {z : FlatPivot.Raw K} {P : K → Prop} {guard : Rows K → Rows K}

omit [Field K] in
theorem path_length (L R B : Finset (Fin d)) (z : FlatPivot.Raw K) (C : Train K n w p) :
    (path L R B z C).length = w.length := by
  induction C <;> simp_all [path]

omit [Field K] in
theorem path_at (L R B : Finset (Fin d)) (z : FlatPivot.Raw K)
    (C : Train K n w p) (i : ℕ) (hi : i < w.length) :
    (path L R B z C).getD i default = ((Flat.data C).getD i default,Partial.flags L R w[i],
      decide (w[i] ∈ B),z.getD w[i].val default) := by
  induction C generalizing i with
  | nil => simp at hi
  | cons G C ih =>
    cases i with
    | zero => rfl
    | succ i => exact ih i (Nat.lt_of_succ_lt_succ hi)

omit [Field K] in
theorem layers_eq (C : Train K n (List.finRange d) p) (l r b : List ℕ) (z : FlatPivot.Raw K) :
    layers (Flat.data C) l r b z = path (side d l) (side d r) (side d b) z C := by
  unfold layers
  apply List.ext_getElem
  · simp [Flat.length,path_length]
  intro i hi hj
  have h : i < (List.finRange d).length := by rwa [path_length] at hj
  have he := path_at (side d l) (side d r) (side d b) z C i h
  rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hj,Option.getD_some] at he
  rw [he,List.getElem_map,List.getElem_range]
  simp [Partial.flags,side]

theorem channels_eq {T : Tensor K n} {D : Data K n L R j} {hd : Disjoint L R}
    (hz : FlatPivot.Represents z D) (hv : D.Valid T hd) :
    channels n j L R B z = Prepare.channels (D.pivot T hd hv) B := by
  funext i x a k
  by_cases hl : i ∈ L
  · have he := hz.left a.1 ⟨i,hl⟩
    simp [FlatPivot.pos] at he
    simp [channels,Partial.flags,hl,probe,Partial.probe,Prepare.channels,Data.pivot,
      weight,he,Fin.val_inj]
    rfl
  by_cases hr : i ∈ R
  · have he := hz.right a.2 ⟨i,hr⟩
    simp [FlatPivot.pos] at he
    simp [channels,Partial.flags,hl,hr,probe,Partial.probe,Prepare.channels,Data.pivot,
      weight,he,Fin.val_inj]
    rfl
  by_cases hb : i ∈ B
  · simp [channels,Partial.flags,hl,hr,hb,probe,Prepare.channels,Data.pivot,
      weight,deltaAt,Fin.val_inj]
  · simpa [channels,Partial.flags,hl,hr,hb,probe,Prepare.channels,Data.pivot,
      weight,FlatPivot.weight,Partial.probe] using hz.base i k

noncomputable def rows (j : ℕ) (guard : Rows K → Rows K) (u : Flat.Data K)
    (l r b : List ℕ) (z : FlatPivot.Raw K) :=
  select (sweep j guard (layers u l r b z)) (keys j 1).length

noncomputable def minor (j : ℕ) (guard : Rows K → Rows K) (u : Flat.Data K)
    (l r : List ℕ) (z : FlatPivot.Raw K) : Mat K j :=
  unpack (state j 1 ((rows j guard u l r [] z).getD 0 []))

noncomputable def coefficients (j : ℕ) (guard : Rows K → Rows K) (u : Flat.Data K)
    (l r b : List ℕ) (z : FlatPivot.Raw K) : List (Mat K j) :=
  let M := minor j guard u l r z
  (rows j guard u l r b z).map fun v => normalized M (state j 1 v)

theorem size (j : ℕ) (guard : Rows K → Rows K) (u : Flat.Data K)
    (l r b : List ℕ) (z : FlatPivot.Raw K) :
    (coefficients j guard u l r b z).length ≤ j*j := by
  rw [coefficients,List.length_map]
  exact (RawBasis.count _ _).trans (by rw [keys_size,mul_one])

structure Safe (j : ℕ) (guard : Rows K → Rows K) (C : Train K n (List.finRange d) 1)
    (l r : List ℕ) (z : FlatPivot.Raw K) : Prop where
  captures : ∀ b, Captures (channels n j (side d l) (side d r) (side d b) z) C
    (rows j guard (Flat.data C) l r b z)

theorem safe {C : Train K n (List.finRange d) 1} {l r : List ℕ}
    (x₀ : Coord n) (hw : ∀ t ≤ (List.finRange d).length, C.bond t ≤ N)
    (hs : ∀ B, FitsSize P (channels n j (side d l) (side d r) B z) C)
    (hg : Preserves P 1 (j*j*N) guard) : Safe j guard C l r z := by
  constructor
  intro b
  rw [rows,layers_eq]
  have h := captures C (List.nodup_finRange _) x₀ (hs (side d b)) hw hg
  refine ⟨fun v hv => h.actual _ (selected _ _ hv),fun x => ?_⟩
  refine (span_le.mpr ?_) (h.spans x)
  rintro _ ⟨v,hv,rfl⟩
  exact linear _ _ hv

variable {C : Train K n (List.finRange d) 1} {l r b : List ℕ}
  {D : Data K n (side d l) (side d r) j} {hd : Disjoint (side d l) (side d r)}

theorem minor_eq (x₀ : Coord n) (hz : FlatPivot.Represents z D) (hv : D.Valid C.eval hd)
    (hs : Safe j guard C l r z) :
    minor j guard (Flat.data C) l r z = (D.pivot C.eval hd hv).minor := by
  let Q := D.pivot C.eval hd hv
  have h := hs.captures []
  rw [channels_eq hz hv,show side d [] = ∅ by ext; simp [side]] at h
  have he (x : Coord n) : unpack (carry (Prepare.channels Q ∅) C x) = Q.minor := by
    rw [← Prepare.fixed_eq]
    exact Prepare.minor_eq C Q (List.nodup_finRange _) (List.toFinset_finRange _) x
  rw [minor]
  cases ht : rows j guard (Flat.data C) l r [] z with
  | nil =>
    have hx := h.spans x₀
    rw [ht] at hx
    have hzero : carry (Prepare.channels Q ∅) C x₀ = 0 := by simpa using hx
    rw [← he x₀,hzero]
    ext a b
    simp [state,project,view,unpack]
    rfl
  | cons v t =>
    rw [ht] at h
    obtain ⟨x,hx⟩ := h.actual v List.mem_cons_self
    change unpack (state j 1 v) = _
    rw [hx]
    exact he x

theorem space_eq (x₀ : Coord n) (hz : FlatPivot.Represents z D) (hv : D.Valid C.eval hd)
    (hs : Safe j guard C l r z) (hl : Disjoint (side d l) (side d b))
    (hr : Disjoint (side d r) (side d b)) :
    Prepare.space (coefficients j guard (Flat.data C) l r b z) = (D.pivot C.eval hd hv).V (side d b) := by
  let Q := D.pivot C.eval hd hv
  have h := hs.captures b
  rw [channels_eq hz hv] at h
  have he : normalized Q.minor = Prepare.scale Q.minor := funext (Prepare.normalized_eq Q.det)
  have hx := Prepare.scale_eq (B := side d b) C Q (List.nodup_finRange _) (List.toFinset_finRange _)
  rw [coefficients,minor_eq x₀ hz hv hs]
  dsimp only
  rw [he,Q.coefficient_span hl hr.symm]
  refine le_antisymm (span_le.mpr ?_) (span_le.mpr ?_)
  · intro a ha
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp ha
    obtain ⟨x,hx'⟩ := h.actual v hv
    rw [hx']
    exact subset_span ⟨_,(hx x).symm⟩
  · rintro _ ⟨y,rfl⟩
    let x : Coord n := fun i => if h : i ∈ side d b then y ⟨i,h⟩ else x₀ i
    have hy : (fun i : ↥(side d b) => x i) = y := funext fun i => by simp [x,i.property]
    have hm := mem_map_of_mem (f := Prepare.scale Q.minor) (h.spans x)
    rw [hx,hy,map_span] at hm
    exact span_mono (by rintro _ ⟨_,⟨v,hv,rfl⟩,rfl⟩; exact List.mem_map.mpr ⟨v,hv,rfl⟩) hm

end TTOrder.FlatChannels
