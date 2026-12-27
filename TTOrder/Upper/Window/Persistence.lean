module

public import TTOrder.Upper.Window.Context
public import TTOrder.Upper.Window.Stable

/-! At an opening the common context has dimension at most three.
Apply persistence at nested cuts of this same context, then choose a
candidate on which regularity is constant. -/

@[expose] public section
namespace TTOrder.Window

open Product Module Frozen

variable {I K : Type} [DecidableEq I] [Fintype I] [Field K] {n : I → ℕ}
  {T : Tensor K n} {J L R S Y : Finset I} {w : List I} {q t u : ℕ}
  {F G D : Finset (Finset I)}
  {p : Pivot T (outer T L R S) Sᶜ (cutRank T S)}
  {A : Subalgebra K (Matrix (Fin (cutRank T S)) (Fin (cutRank T S)) K)}

def regular (hf : UniformFamily p.V (family T L R S) F A)
    (D : Finset (Finset I)) (Q : Finset I) : Prop :=
  letI : CommRing A := hf.commRing
  IsRegular (K := K) (A := A) (M := space (context p A D Q)) (action (context p A D Q))

variable [Infinite K]

theorem persists (W : Window J w G (spanningSize (finrank K A)))
    (ht : T ≠ 0) (hw : Witness T L R S) (hf : UniformFamily p.V (family T L R S) F A)
    (hs : finrank K A = 3) (hg : G ⊆ D) (hd : D ⊆ F) (h : Walk (cutRank T) 4 J Y w)
    (ha : W.a ≤ t) (htu : t ≤ u) (hb : u ≤ W.b)
    (ho : (openBlocks G (cutAt J w u)).Nonempty) :
    regular hf D (cutAt J w t) → regular hf D (cutAt J w u) := by
  let : CommRing A := hf.commRing
  obtain ⟨a,_⟩ := Function.ne_iff.mp ht
  have hlr := (Finset.union_subset W.left_subset W.right_subset).trans hg
  let U := D \ (W.left ∪ W.right)
  have hu : U ⊆ F := Finset.sdiff_subset.trans hd
  have hn : Disjoint U (W.left ∪ W.right) :=
    Finset.disjoint_left.mpr fun _ e => (Finset.mem_sdiff.mp e).2
  have he : W.left ∪ U ∪ W.right = D := by
    ext E
    have h := @hlr E
    simp only [U,Finset.mem_union,Finset.mem_sdiff] at h ⊢
    tauto
  let v := W.placement hw hf (hg.trans hd) hu hn ha (htu.trans hb)
  let z := W.placement hw hf (hg.trans hd) hu hn (ha.trans htu) hb
  have hx : v.allAxes = z.allAxes :=
    (W.placement_axes hw hf (hg.trans hd) hu hn ha (htu.trans hb)).trans
      (W.placement_axes hw hf (hg.trans hd) hu hn (ha.trans htu) hb).symm
  have hl : z.left.xs.length = spanningSize (finrank K A) :=
    (Finset.length_toList _).trans W.left_card
  have hr : z.right.xs.length = spanningSize (finrank K A) :=
    (Finset.length_toList _).trans W.right_card
  have hv : p.context A (cutAt J w t) (v.background p) = context p A D (cutAt J w t) :=
    W.placement_context hw hf (hg.trans hd) hu hn ha (htu.trans hb) he
  have hz : p.context A (cutAt J w u) (z.background p) = context p A D (cutAt J w u) :=
    W.placement_context hw hf (hg.trans hd) hu hn (ha.trans htu) hb he
  have hm : (z.specialized p).rank ≤ 3 := by
    rw [← z.dimension hf hw.bottom.2.2.le (cutRank_compl T S).le a hl hr,hz]
    obtain ⟨B,hB⟩ := ho
    have hx := W.context_bound hw hf ht rfl (hg.trans hd) hd hlr
      (hg (mem_openBlocks.mp hB).1) (ha.trans htu) hb hB
    have hdim : finrank K (space (context p A D (cutAt J w u))) + 1 ≤ 4 :=
      hx.1.trans (hx.2.trans (h.2.2.2 u (hb.trans W.last)))
    omega
  have hm' := v.nested_regular z hf (prefix_mono htu) hx hs hw.bottom.2.2.le
    (cutRank_compl T S).le a hl hr hm
  rw [hv,hz] at hm'
  exact hm'

/-- Two candidates already suffice. D may contain the deleted star in
addition to the tracked family G, and is fixed for all candidate times. -/
theorem three_candidate (W : Window J w G (spanningSize (finrank K A)))
    (ht : T ≠ 0) (hw : Witness T L R S) (hf : UniformFamily p.V (family T L R S) F A)
    (hs : finrank K A = 3) (hg : G ⊆ D) (hd : D ⊆ F) (h : Walk (cutRank T) 4 J Y w)
    (hc : 2 ≤ W.candidates.card) :
    ∃ B ∈ W.candidates, ∃ t, B ∈ openBlocks G (cutAt J w t) ∧
      ∀ u, B ∈ openBlocks G (cutAt J w u) →
        (regular hf D (cutAt J w u) ↔ regular hf D (cutAt J w t)) := by
  apply W.constant_candidate h hc _ (fun t => regular hf D (cutAt J w t))
  · exact fun _ _ ha htu hb _ ho => W.persists ht hw hf hs hg hd h ha htu hb ho
  intro t ha hb
  exact (W.local_bound ht hw hf (hg.trans hd) h ha hb).trans (by omega)

end TTOrder.Window
