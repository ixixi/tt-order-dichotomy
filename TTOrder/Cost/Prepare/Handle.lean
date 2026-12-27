module

public import TTOrder.Cost.Prepare.Loaded

/-! A handler for unresolved rows. A failed pivot search returns a
dummy instruction. This branch is unreachable on a pending row of
a nonzero tensor. -/

@[expose] public section
namespace TTOrder.Prepare
open Search Finset Product Module

variable {I K : Type} [DecidableEq I] [Fintype I] [Field K] [DecidableEq K]
  {n : I → ℕ} {w : List I} {J G S H : Finset I} {k : ℕ}
  (z : Coord n) (C : Train K n w 1)

abbrev Classifier :=
  ∀ {L R : Finset I} {j : ℕ}, Pivot C.eval L R j → Finset (Finset I) → Inspect (Finset I)

def Measures (a : Classifier C) :=
  ∀ {L R : Finset I} {j : ℕ} (P : Pivot C.eval L R j) (F : Finset (Finset I)), j ≤ 4 →
    (∀ B ∈ F, Disjoint L B ∧ Disjoint R B) → (enumerate w F).toFinset = F → (a P F).Exact P.V F

variable (l : List K) (hn : w.Nodup) (ha : w.toFinset = univ)
  (m : Memo I) (v : Values I) (a : Classifier C)

noncomputable def process (S : Finset I) (p : Pending I) : Node I × ℕ :=
  let L := p.outer S
  let t := pivot z C l L Sᶜ p.size
  match he : t.1 with
  | none => (stop I,t.2)
  | some d =>
    let h : Disjoint L Sᶜ := disjoint_compl_right.mono_left sdiff_subset
    let P := d.pivot C.eval h (pivot_some z C l hn ha h he)
    let y := execute C m v P (a P p.pieces) p.pieces S
    (y.1,t.2+y.2)

noncomputable def handler : Handler I :=
  fun S p => .done (process z C l hn ha m v a S p).1

def heavyOps (d t D W g : ℕ) := pivotOps t D W g + batchOps d t D W

variable [Infinite K] {D W : ℕ}

theorem process_spec (ht : C.eval ≠ 0) (single : ∀ i j, SameComponent C.eval i j)
    (hs : 5 < l.toFinset.card) (hw : C.Bounded W) (hd : ∀ i ∈ w, n i ≤ D)
    (hv : Loaded C.eval m v (S \ J).card) (ha' : Measures C a)
    {p : Pending I} (hp : Ready C.eval J H S k p) :
    let out := process z C l hn ha m v a S p
    Rule C.eval m J H S k out.1 ∧ out.2 ≤ heavyOps (Fintype.card I) w.length D W l.length := by
  obtain ⟨d,he,_⟩ := pivot_ready z C l (RingHom.id K) hn ha hs ht hp
  have hc := pivot_cost z C l (p.outer S) Sᶜ (fun t ht => (hw t ht).2) hd hs hp.pivot_size.2
  obtain ⟨L,R,F,r⟩ := p
  obtain ⟨hx,hj,hr,_,_,hno,hF,hbig,hsize⟩ := hp
  dsimp only at hF hsize hbig hx hj hr
  subst F r
  dsimp only [process]
  split
  next h => exact (by rw [h] at he; contradiction)
  next x h =>
    let hdisj : Disjoint (outer C.eval L R S) Sᶜ := disjoint_compl_right.mono_left sdiff_subset
    let P := x.pivot C.eval hdisj (pivot_some z C l hn ha hdisj h)
    have had := ha' P (family C.eval L R S) hx.good
      (fun _ hb => ⟨(hx.tight hb).left,(hx.tight hb).right.symm⟩) (enumerate_blocks ha)
    have hrun := execute_spec C m v ht single hn ha hw hd hv hx hj hno hbig P had H k
    exact ⟨hrun.1,Nat.add_le_add hc hrun.2⟩

theorem handles_handler (ht : C.eval ≠ 0) (single : ∀ i j, SameComponent C.eval i j)
    (hs : 5 < l.toFinset.card) (hw : C.Bounded W) (hd : ∀ i ∈ w, n i ≤ D)
    (hv : Loaded C.eval m v (G \ J).card) (ha' : Measures C a) :
    Handles C.eval m J G k 0 (handler z C l hn ha m v a) := by
  intro S _ hg p hp
  have hb := card_le_card (sdiff_subset_sdiff hg (Subset.refl J))
  exact ⟨(process_spec z C l hn ha m v a ht single hs hw hd (hv.mono hb) ha' hp).1,le_rfl⟩

end TTOrder.Prepare
