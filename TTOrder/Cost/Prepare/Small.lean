module

public import TTOrder.Cost.Prepare.Plan

/-! A direct application with no large-family routine. Absence of
large families is automatic on intervals of fewer than 354 axes. -/

@[expose] public section
namespace TTOrder.Prepare
open Finset Product Search

variable {I K : Type} [DecidableEq I] [Fintype I] [Field K]
  {n : I → ℕ} {J G H S : Finset I} {w : List I} {T : Tensor K n} {k : ℕ}

def Small (T : Tensor K n) (J G : Finset I) (k : ℕ) :=
  ∀ S, J ⊆ S → S ⊆ G → ∀ p, ¬ Ready T J Gᶜ S k p

def skip (I : Type) : Handler I := fun _ _ => .done (stop _)

theorem Small.handles (h : Small T J G k) (m : Memo I) :
    Handles T m J G k 0 (skip I) :=
  fun S hj hs p hp => (h S hj hs p hp).elim

variable [Infinite K]

theorem Ready.axes {p : Pending I} (h : Ready T J H S k p) :
    354 ≤ (S \ J).card := by
  let F := family T p.left p.right S
  have h1 : 177 ≤ F.card := by simpa only [h.pieces] using h.large
  have h2 : F.biUnion id ⊆ S \ J := by
    intro i hi
    obtain ⟨B,hb,hi⟩ := mem_biUnion.mp hi
    exact mem_sdiff.mpr ⟨block_subset h.witness.follows hb hi,
      disjoint_right.mp ((core_disjoint hb).mono_left (h.left.trans h.witness.bottom.1)) hi⟩
  apply le_trans _ (card_le_card h2)
  rw [card_biUnion (show Set.PairwiseDisjoint (F : Set (Finset I)) id from
    fun _ hx _ hy hn => blocks_disjoint hx hy hn)]
  calc
    354 ≤ ∑ _ ∈ F, 2 := by simp; omega
    _ ≤ _ := sum_le_sum (fun B hb => Window.block_size h.witness h.left h.no_single B hb)

theorem small_of_card (h : (G \ J).card < 354) : Small T J G k := by
  intro S _ hs p hp
  exact h.not_ge (hp.axes.trans (card_le_card (sdiff_subset_sdiff hs (Subset.refl J))))

theorem Small.solve (h : Small T J G k) (hw : w.toFinset = univ)
    (hk : 4 ≤ partialRank T J Gᶜ + k) (hj : J ⊆ G)
    (ht : T ≠ 0) (single : ∀ i j, SameComponent T i j) :
    Correct (cutRank T) J G ((search w J G k (skip I)).run (oracle T)) ∧
    (search w J G k (skip I)).tests (oracle T) ≤ calls (Fintype.card I) w.length k 0 := by
  obtain ⟨m,hm⟩ := ready_exists ht single
  exact (h.handles m).solve hw hk hj ht single (hm _)

theorem Small.root (h : Small T ∅ univ 3) (hw : w.toFinset = univ)
    (ht : T ≠ 0) (single : ∀ i j, SameComponent T i j) :
    OrderAnswer T 4 ((search w ∅ univ 3 (skip I)).run (oracle T)) ∧
    (search w ∅ univ 3 (skip I)).tests (oracle T) ≤ calls (Fintype.card I) w.length 3 0 := by
  obtain ⟨m,hm⟩ := ready_exists ht single
  exact (h.handles m).root hw ht single (hm _)

theorem Small.on_train {L : Type} [Field L] [DecidableEq L] (φ : L →+* K)
    (C : Train L n w 1) (l : List L) (hn : w.Nodup) (ha : w.toFinset = univ)
    (hs : 5 < l.toFinset.card)
    {D W : ℕ} (hw : ∀ t ≤ w.length, C.bond t ≤ W) (hd : ∀ i ∈ w, n i ≤ D)
    (h : Small (fun x => φ (C.eval x)) ∅ univ 3)
    (ht : (fun x => φ (C.eval x)) ≠ 0)
    (single : ∀ i j, SameComponent (fun x => φ (C.eval x)) i j) :
    let a := play C l (search w ∅ univ 3 (skip I))
    OrderAnswer (fun x => φ (C.eval x)) 4 a.1 ∧
    a.2 ≤ calls (Fintype.card I) w.length 3 0 * capOps w.length D W l.length 5 := by
  obtain ⟨hc,hb⟩ := h.root ha ht single
  exact ⟨(play_eq C l φ hn ha hs _) ▸ hc, (play_cost C l φ hn ha hs hw hd _).trans
    (Nat.mul_le_mul_right _ hb)⟩

end TTOrder.Prepare
