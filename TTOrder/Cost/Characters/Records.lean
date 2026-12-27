module

public import TTOrder.Cost.Characters.Roots

/-! Each output record stores the chosen matrix, two inspected
positions and the image of the chosen matrix under one character.
Reading the record on any element of the algebra gives its image. -/

@[expose] public section
namespace TTOrder.Characters

open Module

variable {K : Type} [Field K] {j : ℕ}
  {A : Subalgebra K (Mat K j)} {roots : K × K → List K} {Z : A} {p : Site j}

theorem roots_perm (ha : finrank K A = 2) (hz : delta p Z.val ≠ 0) (h : Exact roots) :
    (roots (poly p Z.val)).Perm ((chars A ha).map fun χ => χ Z) := by
  have hi : Function.Injective (fun χ : A →ₐ[K] K => χ Z) := by
    intro χ ψ he
    apply AlgHom.ext
    intro Y
    rw [← value_eq ha hz χ Y,← value_eq ha hz ψ Y,show χ Z = ψ Z from he]
  refine (List.perm_ext_iff_of_nodup (h.nodup _) ((nodup_chars A ha).map hi)).mpr ?_
  intro t
  rw [h.mem,List.mem_map]
  constructor
  · intro ht
    obtain ⟨χ,he,_⟩ := of_root ha hz ht
    exact ⟨χ,mem_chars A ha χ,he⟩
  · rintro ⟨χ,_,rfl⟩
    exact isRoot ha hz χ

abbrev Record (K : Type) (j : ℕ) := (Mat K j × Site j) × K

def read (z : Record K j) (Y : Mat K j) : K :=
  value z.1.2 z.1.1 z.2 Y

variable [DecidableEq K]

noncomputable def sites (L : List (Mat K j)) : List (Mat K j × Site j) :=
  (L.flatMap fun Z => (Finset.univ : Finset (Site j)).toList.map fun p => (Z,p)).filter
    fun a => !(decide (delta a.2 a.1 = 0))

noncomputable def records (roots : K × K → List K) (L : List (Mat K j)) :
    List (Record K j) :=
  ((sites L).take 1).flatMap fun a => (roots (poly a.2 a.1)).map fun t => (a,t)

theorem sites_iff {L : List (Mat K j)} {Y : Mat K j} :
    (Y,p) ∈ sites L ↔ Y ∈ L ∧ delta p Y ≠ 0 := by
  simp [sites,List.mem_flatMap]

theorem records_perm (ha : finrank K A = 2) {L : List (Mat K j)}
    (hL : Submodule.span K {Y | Y ∈ L} = A.toSubmodule) (h : Exact roots) :
    ∃ code : (A →ₐ[K] K) → Record K j, (records roots L).Perm ((chars A ha).map code) ∧
      ∀ χ, ∀ Y : A, read (code χ) Y.val = χ Y := by
  obtain ⟨Z,hZ,p,hp⟩ := exists_site ha hL
  have hm := (sites_iff (L := L)).mpr ⟨hZ,hp⟩
  have he := List.ne_nil_of_mem hm
  obtain ⟨⟨Y,q⟩,l,h₀⟩ := List.exists_cons_of_ne_nil he
  have hq := (sites_iff (p := q) (Y := Y) (L := L)).mp (by rw [h₀]; exact List.mem_cons_self)
  have hY : Y ∈ A.toSubmodule := by
    rw [← hL]
    exact Submodule.subset_span hq.1
  let B : A := ⟨Y,hY⟩
  refine ⟨fun χ => ((Y,q),χ B),?_,fun χ X => value_eq ha (Z := B) hq.2 χ X⟩
  have hr := (roots_perm ha (Z := B) hq.2 h).map fun t => ((Y,q),t)
  simpa [records,h₀,B,Function.comp_def] using hr

theorem records_length (ha : finrank K A = 2) {L : List (Mat K j)}
    (hL : Submodule.span K {Y | Y ∈ L} = A.toSubmodule) (h : Exact roots) :
    (records roots L).length ≤ 2 := by
  obtain ⟨_,hp,_⟩ := records_perm ha hL h
  rw [hp.length_eq,List.length_map]
  exact length_chars A ha

end TTOrder.Characters
