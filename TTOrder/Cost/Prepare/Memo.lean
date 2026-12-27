module

public import TTOrder.Cost.Prepare.Catalogue
public import TTOrder.Cost.Prepare.Interval

/-! Process distinct interiors by increasing size. Each entry stores
the two exterior groups and the computed answer. The total row
function in its certificate is never consulted by a later lookup. -/

@[expose] public section
namespace TTOrder.Prepare
open Search Finset

structure Entry (I : Type) where
  cert : Interval I
  answer : Option (List I)
  charge : ℕ

abbrev Archive (I : Type) := Finset I → Entry I

variable {I K : Type} [DecidableEq I]

def Archive.memo (a : Archive I) : Memo I := fun B => (a B).cert
def Archive.values (a : Archive I) : Values I := fun B => (a B).answer

theorem store_outside {X A : Type} [DecidableEq X] (l : List X) (z f : X → A)
    {i : X} (h : i ∉ l) : Recover.store l z f i = z i := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.mem_cons,not_or] at h
    exact (Function.update_of_ne h.1 _ _).trans (ih h.2)

variable [Fintype I] [Field K] [DecidableEq K]
  {n : I → ℕ} {w : List I} {B : Finset I} {t D W : ℕ}
  (z : Coord n) (C : Train K n w 1) (l : List K) (hn : w.Nodup)
  (ha : w.toFinset = univ) (y : Book I)

noncomputable def install (a : Archive I) (B : Finset I) : Entry I :=
  let J := y.left B
  let H := (J ∪ B)ᶜ
  ⟨⟨J,H,fullRows z C l hn ha a.memo a.values J Hᶜ 2⟩,
    (interval z C l hn ha a.memo a.values J Hᶜ 2).1,
    expense z C l hn ha a.memo a.values J Hᶜ 2⟩

noncomputable def archive : ℕ → Archive I
  | 0 => fun _ => ⟨⟨∅,∅,fun _ => stop I⟩,none,0⟩
  | t+1 =>
    let a := archive t
    Recover.store (y.items.filter (fun B => B.card = t)) a (install z C l hn ha y a)

theorem archive_keep (h : B.card ≠ t) :
    archive z C l hn ha y (t+1) B = archive z C l hn ha y t B := by
  rw [archive]
  exact store_outside _ _ _ (by simp [h])

theorem archive_new (h : B.card = t) (hb : B ∈ y.items) :
    archive z C l hn ha y (t+1) B = install z C l hn ha y (archive z C l hn ha y t) B := by
  rw [archive]
  exact Recover.store_mem _ _ _ _ (List.mem_filter.mpr ⟨hb,decide_eq_true h⟩)

variable [Infinite K] (ht : C.eval ≠ 0) (single : ∀ i j, SameComponent C.eval i j)
  (hs : 5 < l.toFinset.card) (hw : C.Bounded W) (hd : ∀ i ∈ w, n i ≤ D)
  (hy : y.Valid C.eval)
include ht single hs hw hd hy

theorem install_spec {a : Archive I} (hm : Stage C.eval t a.memo)
    (hv : Loaded C.eval a.memo a.values t) (h : B.card = t) (hb : B ∈ y.items) :
    let e := install z C l hn ha y a B
    Install C.eval a.memo B e.cert ∧
    e.answer = Search.run (cutRank C.eval) e.cert.left e.cert.rightᶜ e.cert.plan ∧
    e.charge ≤ intervalOps (Fintype.card I) w.length D W l.length 2 := by
  have g := hy.2.2 B hb
  let J := y.left B
  let H := (J ∪ B)ᶜ
  have he : (Hᶜ \ J).card = t := by rw [g.diff,h]
  have hk : 4 ≤ partialRank C.eval J Hᶜᶜ + 2 := by
    rw [compl_compl]
    have hx := linked_two single g.left g.right g.disjoint
    exact Nat.add_le_add_right hx 2
  have hj : J ⊆ Hᶜ := fun i hi => mem_compl.mpr (disjoint_left.mp g.disjoint hi)
  have hv' : Loaded C.eval a.memo a.values (Hᶜ \ J).card := he.symm ▸ hv
  have hm' : Search.Ready C.eval a.memo (Hᶜ \ J).card := he.symm ▸ hm.ready ht single
  obtain ⟨hp,hv'',hc⟩ := interval_spec z C l hn ha a.memo a.values ht single hs hw hd hv' hk hj hm'
  exact ⟨⟨g,hp⟩,hv'',hc⟩

theorem archive_spec (t : ℕ) :
    let a := archive z C l hn ha y t
    Stage C.eval t a.memo ∧ Loaded C.eval a.memo a.values t ∧
      ∀ B ∈ y.items, B.card < t →
        (a B).charge ≤ intervalOps (Fintype.card I) w.length D W l.length 2 := by
  induction t with
  | zero => exact ⟨.start,fun _ h => (Nat.not_lt_zero _ h).elim,
      fun _ _ h => (Nat.not_lt_zero _ h).elim⟩
  | succ t ih =>
    obtain ⟨hm,hv,hc⟩ := ih
    have step := fun {B : Finset I} (h : B.card = t) (hb : B ∈ y.items) =>
      install_spec z C l hn ha y ht single hs hw hd hy hm hv h hb
    refine ⟨.next hm ?_ ?_,?_,?_⟩
    · intro B h
      exact congrArg Entry.cert (archive_keep z C l hn ha y h)
    · intro B h hu
      have hb := hy.mem.mpr hu
      unfold Archive.memo
      rw [archive_new z C l hn ha y h hb]
      exact (step h hb).1
    · intro B h hu
      unfold Archive.memo Archive.values
      by_cases he : B.card = t
      · have hb := hy.mem.mpr hu
        rw [archive_new z C l hn ha y he hb]
        exact (step he hb).2.1
      rw [archive_keep z C l hn ha y he]
      exact hv B (by omega) hu
    · intro B hb h
      by_cases he : B.card = t
      · rw [archive_new z C l hn ha y he hb]
        exact (step he hb).2.2
      rw [archive_keep z C l hn ha y he]
      exact hc B hb (by omega)

end TTOrder.Prepare
