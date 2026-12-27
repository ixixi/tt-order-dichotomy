module

public import TTOrderMachine.Resolve.Apply
public import TTOrderMachine.Resolve.Time
public import TTOrderMachine.Resolve.Fields
public import TTOrderMachine.FlatFactor
public import TTOrder.Cost.FlatChars

/-! Recover the exterior axes from the list of pieces and select the
fixed-size machine indexed by the rank at the target. -/

@[expose] public section
namespace TTOrder.Resolve.Kit
open Queue Encoding RawBasis Product Module Finset

variable {K L F : Type} [Field K] [Field L] [DecidableEq L] [Field F] {c : Code K}
  {r : Reader c} {φ : K →+* L} {ψ : L →+* F} {e : L ↪ Encoding.Bits}
  (k : Kit r φ ψ e) {s : Encoding.Bits} {u : Input K} {j : ℕ}

theorem exterior {I : Type} [DecidableEq I] {v : View I} {l : Batch}
    {U : Finset (Finset I)} (hl : Lists l v U) (S : Finset I) :
    minus (v.key S) l.flatten = v.key (S \ U.biUnion id) := by
  have he (i : I) : v.name i ∈ l.flatten ↔ i ∈ U.biUnion id := by
    rw [List.mem_flatten,mem_biUnion]
    constructor
    · rintro ⟨y,hy,hm⟩
      obtain ⟨B,hb,rfl⟩ := hl.decode hy
      exact ⟨B,hb,(v.mem B i).mp hm⟩
    · rintro ⟨B,hb,hi⟩
      exact ⟨_,hl.mem_key.mpr hb,(v.mem B i).mpr hi⟩
  simp only [minus,View.key,List.filter_map,List.filter_filter,Function.comp_def,he]
  congr 1
  apply List.filter_congr
  intro i _
  apply Bool.eq_iff_iff.mpr
  simp [and_comm]

theorem heavy_eq (s : Encoding.Bits) (m : Store) (S : Word) (U : Batch) (hj : j ≤ 4) :
    k.heavy s m S U j = k.process j s (minus S U.flatten)
      (FlatBook.neg (List.range (k.parse s).length) S) m S U := by
  interval_cases j <;> rfl

variable [Infinite F]

theorem resolves (hu : Input.decode r s = some u) (ht : ambient φ ψ u ≠ 0)
    (single : ∀ i j, SameComponent (ambient φ ψ u) i j) :
    Resolves (Low.view u.d) (ambient φ ψ u) (k.heavy s) := by
  intro M J H S q m f hm w hw l hl
  have hn : List.range (k.parse s).length = FlatBook.ground (Low.view u.d) := by
    rw [k.data hu,Flat.length,List.length_finRange]
    exact (Fixed.range_pos _).symm
  rw [k.heavy_eq _ _ _ _ hw.pivot_size.2,hn,FlatBook.neg_key,exterior hl]
  have he := hw.outer_eq
  rw [Prepare.Pending.outer] at he
  rw [he,hw.size]
  have hx := hw.witness
  obtain ⟨P,hP⟩ := k.access hu _ _ (side_key _) (side_key _)
    (disjoint_compl_right.mono_left core_subset) (hx.good.trans (by decide)) hx.partial_eq.ge
  exact hP.result ht single hx hw.left hm hw.no_single (hw.pieces ▸ hl) (hw.pieces ▸ hw.large)

include k in
theorem connected [DecidableEq K] {d : K ↪ Encoding.Bits}
    (t : RawBasis.Test r 4 d) (p : Partial.Probe r (ψ.comp φ)) :
    Grouping.ConnectedSearch r (ψ.comp φ) 4 :=
  Queue.connected t p k.heavy k.time fun hs => k.resolves hs

end TTOrder.Resolve.Kit
