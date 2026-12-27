module

public import TTOrder.Cost.Prepare.Handle
public import TTOrder.Cost.Prepare.Minor

/-! A classifier on the original input cores. Repeated occurrences
of a block in generator candidates reuse its stored spanning list. -/

@[expose] public section
namespace TTOrder.Prepare
open Product Finset Submodule

variable {I K : Type} [DecidableEq I] [Fintype I] [Field K] [DecidableEq K]
  {n : I → ℕ} {w : List I} {j : ℕ} {L R B : Finset I}
  (C : Train K n w 1) (P : Pivot C.eval L R j)

def coefficients (M : Mat K j) (B : Finset I) :=
  prune ((collect (channels P B) C).1.map (normalized M))

theorem coefficients_size (M : Mat K j) (B : Finset I) :
    (coefficients C P M B).length ≤ j*j := (prune_spec _).1

omit [DecidableEq K] in
theorem scale_eq (hn : w.Nodup) (ha : w.toFinset = univ) (x : Coord n) :
    scale P.minor (carry (channels P B) C x) = P.coefficient B (fun i => x i) := by
  change unpack _ * P.minor⁻¹ = _
  rw [carry_eq C P hn ha]
  rfl

theorem coefficient_space (z : Coord n) (hn : w.Nodup) (ha : w.toFinset = univ)
    (hl : Disjoint L B) (hr : Disjoint R B) :
    space (coefficients C P (minor C P z) B) = P.V B := by
  rw [coefficients,(prune_spec _).2,minor_eq C P hn ha,P.coefficient_span hl hr.symm]
  have he : normalized P.minor = scale P.minor := funext (normalized_eq P.det)
  rw [he]
  refine le_antisymm (span_le.mpr ?_) (span_le.mpr ?_)
  · intro a ha'
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp ha'
    obtain ⟨x,rfl⟩ := collect_sound _ z C hn _ hv
    exact subset_span ⟨_,(scale_eq C P hn ha x).symm⟩
  · rintro _ ⟨y,rfl⟩
    let x : Coord n := fun i => if h : i ∈ B then y ⟨i,h⟩ else z i
    have hx : (fun i : ↥B => x i) = y := funext fun i => by simp [x,i.property]
    have hh := collect_span (channels P B) C x
    have hm : scale P.minor (carry (channels P B) C x) ∈
        (span K {v | v ∈ (collect (channels P B) C).1}).map (scale P.minor) :=
      mem_map_of_mem hh
    rw [scale_eq C P hn ha,hx,map_span] at hm
    exact span_mono (by rintro _ ⟨b,hb,rfl⟩; exact List.mem_map.mpr ⟨_,hb,rfl⟩) hm

def classify (z : Coord n) : Classifier C :=
  fun {_ _ _} P F =>
    let M := minor C P z
    let l := enumerate w F
    let v := Recover.store l (fun _ => []) (coefficients C P M)
    inspect v l

theorem measures_classify (z : Coord n) (hn : w.Nodup) (ha : w.toFinset = univ) :
    Measures C (classify C z) := by
  intro L R j P F _ hF he
  unfold classify
  apply inspect_exact he
  intro B hb
  rw [Recover.store_mem _ _ _ B (List.mem_toFinset.mp (he.symm ▸ hb))]
  exact coefficient_space C P z hn ha (hF _ hb).1 (hF _ hb).2

end TTOrder.Prepare
