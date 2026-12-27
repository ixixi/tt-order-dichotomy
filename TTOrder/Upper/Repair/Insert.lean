module

public import TTOrder.Upper.Repair.Bridge
public import TTOrder.Upper.Window
public import TTOrder.Upper.Selection.Context

/-! A common context certifies both inserted orders, including their
endpoints. The chosen gap is the only place where the type is needed. -/

@[expose] public section
namespace TTOrder.Repair

open Finset Module Product Selection

variable {I K : Type} [Fintype I] [DecidableEq I] [Field K] [Infinite K]
  {n : I → ℕ} {T : Tensor K n} {B Z J L R S Q P : Finset I}
  {w u v : List I} {t : ℕ} {D F U V : Finset (Finset I)}
  {p : Pivot T (outer T L R S) Sᶜ (cutRank T S)}
  {A : Subalgebra K (Matrix (Fin (cutRank T S)) (Fin (cutRank T S)) K)}
  {τ : Kind K A}

theorem transfer_type (hw : Witness T L R S)
    (hf : UniformFamily p.V (family T L R S) F A) (hd : D ⊆ F)
    (he : P \ D.biUnion id = Q \ D.biUnion id) (ha : AtCut hf D Q τ) :
    AtCut hf D P τ := by
  unfold AtCut
  rw [Window.context_congr hw hf hd he]
  exact ha

theorem insert_block (ht : T ≠ 0) (hw : Witness T L R S)
    (hf : UniformFamily p.V (family T L R S) F A) (hd : D ⊆ F)
    (hu : U.card = spanningSize (finrank K A)) (hv : V.card = spanningSize (finrank K A))
    (gap : Gap D U V B Q) (ha : AtCut hf D Q τ) (hi : Internal hf B τ u) :
    Walk (cutRank T) 4 (Q \ B) (Q ∪ B) u := by
  refine gap.insert_path hi ?_
  intro P hp he
  have he' := Window.restore_one ht hw hf hd hp.left hp.right hu hv
    hp.before hp.after hp.active hp.free hp.whole
  rw [test_inter]
  exact he'.trans (test_frozen hf (transfer_type hw hf hd he ha) (hd hp.active))

theorem restore_order (ht : T ≠ 0) (hw : Witness T L R S) (hj : J ⊆ L)
    (hf : UniformFamily p.V (family T L R S) F A) (hd : D ⊆ F)
    (hu : U.card = spanningSize (finrank K A)) (hv : V.card = spanningSize (finrank K A))
    (hz : Z ∈ D) (hfz : Z ∉ U ∪ V) (h : Walk (cutRank T) 4 J (S \ Z) w)
    (hit : t ≤ w.length) (gap : Gap D U V B (cutAt J w t)) (hb : B ≠ Z)
    (ha : AtCut hf D (cutAt J w t) τ) (hi : Internal hf B τ u) (hi' : Internal hf Z τ v) :
    Walk (cutRank T) 4 J S (spliceOrder w B t u v) := by
  refine bridge ht hw hj hf hd hu hv hz hfz h hit gap
    (insert_block ht hw hf hd hu hv gap ha hi) ?_
  obtain ⟨a,he⟩ := gap.next hz hfz
  have hz' : Disjoint (cutAt J w t ∪ B) Z :=
    disjoint_union_left.mpr ⟨(subset_sdiff.mp (h.inside hit).2).2,
      gap.pairwise _ gap.active _ hz hb⟩
  have walk := insert_block ht hw hf hd hu hv a (transfer_type hw hf hd he ha) hi'
  rwa [sdiff_eq_self_of_disjoint hz'] at walk

end TTOrder.Repair
