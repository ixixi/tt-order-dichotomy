module

public import TTOrder.Cost.Queue.Store
public import TTOrder.Cost.FlatBook
public import TTOrder.Cost.Queue.Walk

/-! Simultaneous update of the catalogue. After t rounds all interiors
with fewer than t axes have certified answers. Recomputing shorter
entries is harmless since later steps accept any correct witness. -/

@[expose] public section
namespace TTOrder.Queue
open Search Finset

variable {I K : Type} [DecidableEq I] [Fintype I] [Field K] {n : I → ℕ}
  {v : View I} {T : Tensor K n} {m : Store} {N t : ℕ} {e : Engine}
  {J G : Finset I}

structure Runs (e : Engine) (v : View I) (T : Tensor K n) (N : ℕ) : Prop where
  nonzero : T ≠ 0
  single : ∀ i j, SameComponent T i j
  ground : e.ground = v.ground
  catalogue : FlatBook.Correct v T e.entries
  keeps : ∀ l, FitsSpace N l → e.guard l = l
  local_job : ∀ m J G k, J ⊆ G → k ≤ 3 → 4 ≤ partialRank T J Gᶜ + k →
    Stored v T m (G \ J).card → ∃ a, Implements (e.job m (v.key J) (v.key Gᶜ) k)
      v N (cutRank T) J G a

namespace Runs
variable (h : Runs e v T N)
include h

theorem refresh (hs : Stored v T m t) : Stored v T (e.refresh m) (t+1) := by
  intro B hb hu
  obtain ⟨p,hp,he⟩ := List.mem_map.mp (h.catalogue.complete B hu)
  obtain ⟨C,X,Y,rfl,_,g⟩ := h.catalogue.sound p hp
  have hcb : C = B := v.inj he
  subst C
  have hj : X ⊆ Yᶜ := fun _ hi => mem_compl.mpr (disjoint_left.mp g.disjoint hi)
  have hk : 4 ≤ partialRank T X Yᶜᶜ + 2 := by
    rw [compl_compl]
    have ht := linked_two h.single g.left g.right g.disjoint
    omega
  obtain ⟨a,ha⟩ := h.local_job m X Yᶜ 2 hj (by decide) hk
    (hs.mono (by rw [g.diff]; omega))
  rw [compl_compl] at ha
  obtain ⟨o,ho,hy⟩ := ha.exact_output
  refine ⟨X,Y,o,g,ho,?_⟩
  rw [Engine.refresh,show v.key B = (v.key B,v.key X,v.key Y).1 from rfl,
    read_map h.catalogue.nodup e m hp]
  simp only [Engine.save]
  rw [h.keeps _ ha.out_size,hy]

theorem stored (t : ℕ) : Stored v T (e.store t) t := by
  induction t with
  | zero => exact fun B hb => (Nat.not_lt_zero _ hb).elim
  | succ t ih => exact h.refresh ih

theorem answer :
    ∃ o, Correct (cutRank T) ∅ univ o ∧ e.solve = word v o := by
  have hl : e.ground.length = ((univ : Finset I) \ ∅).card := by
    rw [h.ground,sdiff_empty,card_univ]
    exact FlatBook.ground_length v
  obtain ⟨a,ha⟩ := h.local_job (e.store e.ground.length) ∅ univ 3 (empty_subset _)
    le_rfl (by simp [partialRank_empty h.nonzero]) ((h.stored _).mono hl.ge)
  rw [compl_univ,show v.key ∅ = [] by simp [View.key]] at ha
  exact ha.exact_output

theorem order (ho : HasOrder T 4) :
    ∃ w, Fits T 4 w ∧ e.solve = [w.map v.name] := by
  obtain ⟨o,he,hh⟩ := h.answer
  cases o with
  | none => exact (he.2.mp rfl ((reach_univ_iff T (by decide : 1 ≤ 4)).mpr ho)).elim
  | some w => exact ⟨w,(walk_univ_iff T (by decide : 1 ≤ 4)).mp (he.1 _ rfl),hh⟩

end Runs
end TTOrder.Queue
