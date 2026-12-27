module

public import TTOrder.Cost.Prepare.Memo
public import TTOrder.Cost.Prepare.Small

/-! A width-four search for a nonzero connected input train. Neither
a list of usable interiors nor a schedule of row instructions is an
argument. The charge counts the arithmetic of rank probes, pivot
selection, the coefficient sweeps and small-matrix inspections.
As in the interval bound, it excludes index manipulation, character
enumeration, and formation of the auxiliary cores. -/

@[expose] public section
namespace TTOrder.Prepare
open Search Finset

variable {I K : Type} [DecidableEq I] [Fintype I] [Field K] [DecidableEq K]
  {n : I → ℕ} {w : List I} {D W : ℕ}
  (z : Coord n) (C : Train K n w 1) (l : List K) (hn : w.Nodup)
  (ha : w.toFinset = univ) (y : Book I)

noncomputable def finalStage :=
  let a := archive z C l hn ha y (Fintype.card I)
  let q := interval z C l hn ha a.memo a.values ∅ univ 3
  (q.1,(y.items.map (fun B => (a B).charge)).sum +
    expense z C l hn ha a.memo a.values ∅ univ 3)

noncomputable def component : Option (List I) × ℕ :=
  let b := play C l (catalogue w)
  let out := finalStage z C l hn ha b.1
  (out.1,b.2 + out.2)

def finalOps (d a D W g : ℕ) :=
  (4*d-6)*intervalOps d a D W g 2 + intervalOps d a D W g 3

def componentOps (d D W g : ℕ) :=
  bookCalls d d * capOps d D W g 5 + finalOps d d D W g

variable [Infinite K] (ht : C.eval ≠ 0) (single : ∀ i j, SameComponent C.eval i j)
  (hs : 5 < l.toFinset.card) (hw : C.Bounded W) (hd : ∀ i ∈ w, n i ≤ D)
include ht single hs hw hd

theorem final_spec (hy : y.Valid C.eval) :
    let out := finalStage z C l hn ha y
    OrderAnswer C.eval 4 out.1 ∧ out.2 ≤ finalOps (Fintype.card I) w.length D W l.length := by
  let a := archive z C l hn ha y (Fintype.card I)
  obtain ⟨hm,hv,hc⟩ := archive_spec z C l hn ha y ht single hs hw hd hy (Fintype.card I)
  have he : ((univ : Finset I) \ ∅).card = Fintype.card I := by simp
  have hv' : Loaded C.eval a.memo a.values ((univ : Finset I) \ ∅).card := he.symm ▸ hv
  have hm' : Search.Ready C.eval a.memo ((univ : Finset I) \ ∅).card :=
    he.symm ▸ hm.ready ht single
  obtain ⟨hp,ho,hcost⟩ := interval_spec z C l hn ha a.memo a.values ht single hs hw hd
    hv' (k := 3) (by simp [partialRank_empty ht]) (empty_subset _) hm'
  have hb : Built C.eval a.memo (fullRows z C l hn ha a.memo a.values ∅ univ 3) := ⟨hm,hp⟩
  have hres := (hb.sound ht single).2
  rw [← ho] at hres
  refine ⟨hres,Nat.add_le_add ?_ hcost⟩
  exact (sum_cost _ _ (fun B h => hc B h (key_card_lt (mem_keys.mpr (hy.mem.mp h))))).trans
    (Nat.mul_le_mul_right _ hy.size)

theorem component_spec :
    let out := component z C l hn ha
    OrderAnswer C.eval 4 out.1 ∧ out.2 ≤ componentOps (Fintype.card I) D W l.length := by
  let b := play C l (catalogue w)
  have hy : b.1.Valid C.eval := by
    rw [show b.1 = (catalogue w).run (oracle C.eval) from play_eq C l (RingHom.id K) hn ha hs _]
    exact catalogue_spec ha (linked_two single)
  obtain ⟨he,hc⟩ := final_spec z C l hn ha b.1 ht single hs hw hd hy
  have hq := (play_cost C l (RingHom.id K) hn ha hs (fun t ht => (hw t ht).2) hd
    (catalogue w)).trans (Nat.mul_le_mul_right _ (catalogue_cost _))
  have hlen : w.length = Fintype.card I := by
    rw [← List.toFinset_card_of_nodup hn,ha,card_univ]
  refine ⟨he,?_⟩
  have htot := Nat.add_le_add hq hc
  unfold componentOps
  rw [hlen] at htot
  exact htot

end TTOrder.Prepare
