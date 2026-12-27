module

public import TTOrder.Cost.Prepare.InspectCost

/-! Solve one interval with previously stored answers. The cost
combines rank queries, pivot search, coefficient-space computation,
algebra extraction and auxiliary sweeps at reached rows. It excludes
index handling, character enumeration and assembling auxiliary cores. -/

@[expose] public section
namespace TTOrder.Prepare
open Search Finset Product High

variable {I K : Type} [DecidableEq I] [Fintype I] [Field K] [DecidableEq K]
  {n : I → ℕ} {w : List I} {J G S : Finset I} {k D W : ℕ}
  (z : Coord n) (C : Train K n w 1) (l : List K) (hn : w.Nodup)
  (ha : w.toFinset = univ) (m : Memo I) (v : Values I)

noncomputable def routine :=
  handler z C l hn ha m v (classify C z)

noncomputable def fullRows (J G : Finset I) (k : ℕ) :=
  issued (plan w J G k (routine z C l hn ha m v)) (oracle C.eval)

noncomputable def interval (J G : Finset I) (k : ℕ) :=
  play C l (search w J G k (routine z C l hn ha m v))

noncomputable def extra (J G S : Finset I) (k : ℕ) :=
  match (row w J Gᶜ S k).run (oracle C.eval) with
  | .inl _ => 0
  | .inr p =>
    let t := pivot z C l (p.outer S) Sᶜ p.size
    let x := process z C l hn ha m v (classify C z) S p
    match he : t.1 with
    | none => x.2
    | some d =>
      let h : Disjoint (p.outer S) Sᶜ := disjoint_compl_right.mono_left sdiff_subset
      let P := d.pivot C.eval h (pivot_some z C l hn ha h he)
      x.2 + classCharge C z P p.pieces

noncomputable def expense (J G : Finset I) (k : ℕ) :=
  (interval z C l hn ha m v J G k).2 +
  ∑ S ∈ reached (fullRows z C l hn ha m v J G k) G G.card, extra z C l hn ha m v J G S k

def intervalOps (d t D W g k : ℕ) :=
  calls d t k 0 * capOps t D W g 5 +
  tableBound d (k+k+176) * (heavyOps d t D W g + classOps t D W)

variable [Infinite K] (ht : C.eval ≠ 0) (single : ∀ i j, SameComponent C.eval i j)
  (hs : 5 < l.toFinset.card) (hw : C.Bounded W) (hd : ∀ i ∈ w, n i ≤ D)
  (hv : Loaded C.eval m v (G \ J).card) (hk : 4 ≤ partialRank C.eval J Gᶜ + k)
include ht single hs hw hd hv hk

theorem extra_cost (hj : J ⊆ S) (hg : S ⊆ G) :
    extra z C l hn ha m v J G S k ≤
      heavyOps (Fintype.card I) w.length D W l.length + classOps w.length D W := by
  have h := row_spec ha hj (disjoint_compl_right.mono_left hg) hk
  rw [extra]
  cases he : (row w J Gᶜ S k).run (oracle C.eval) with
  | inl => exact Nat.zero_le _
  | inr p =>
    rw [he] at h
    have hp : Ready C.eval J Gᶜ S k p := h
    have hq := process_spec z C l hn ha m v (classify C z) ht single hs hw hd
      (hv.mono (card_le_card (sdiff_subset_sdiff hg (Subset.refl J))))
      (measures_classify C z hn ha) hp
    dsimp only
    split
    · exact hq.2.trans (Nat.le_add_right _ _)
    · exact Nat.add_le_add hq.2 (class_cost C z _ _ hp.pivot_size.2 hw hd)

theorem interval_spec (hj : J ⊆ G) (hm : Search.Ready C.eval m (G \ J).card) :
    let a := fullRows z C l hn ha m v J G k
    Search.Program C.eval m J G k a ∧
    (interval z C l hn ha m v J G k).1 = Search.run (cutRank C.eval) J G a ∧
    expense z C l hn ha m v J G k ≤ intervalOps (Fintype.card I) w.length D W l.length k := by
  intro a
  have hu : Handles C.eval m J G k 0 (routine z C l hn ha m v) :=
    handles_handler z C l hn ha m v _ ht single hs hw hd hv (measures_classify C z hn ha)
  have hp : Search.Program C.eval m J G k a := hu.program ha hk hj
  have hb := hp.bounded ht single hm
  have hcard := hb.entries
  rw [hb.1.visits] at hcard
  have he := solve_spec (w := w) (c := rowCalls w.length k) (T := C.eval)
    (q := plan w J G k (routine z C l hn ha m v)) hb.1
    (fun S h => children_rule ha (hu.local_rule ha hk (hb.1.inside h).1 (hb.1.inside h).2).1)
    (fun S h => (hu.local_rule ha hk (hb.1.inside h).1 (hb.1.inside h).2).2)
  refine ⟨hp,?_,?_⟩
  · rw [interval,play_eq C l (RingHom.id K) hn ha hs]
    exact he.1
  · refine Nat.add_le_add
      ((play_cost C l (RingHom.id K) hn ha hs (fun i hi => (hw i hi).2) hd _).trans
        (Nat.mul_le_mul_right _ (he.2.trans (Nat.mul_le_mul_right _ hcard)))) ?_
    · refine le_trans ?_ (Nat.mul_le_mul_right _ hcard)
      rw [← smul_eq_mul,← sum_const]
      apply sum_le_sum
      exact fun S h => extra_cost z C l hn ha m v ht single hs hw hd hv hk
        (hb.1.inside h).1 (hb.1.inside h).2

end TTOrder.Prepare
