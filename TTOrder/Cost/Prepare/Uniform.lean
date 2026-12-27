module

public import TTOrder.Cost.Prepare.Inspect

/-! Correctness of the finite choice of a uniform family. Taking all
internally commuting indices in the pool retains at least as many
indices as deleting a greedy generating set. -/

@[expose] public section
namespace TTOrder.Prepare
open Module Finset

namespace Inspect
variable {I K : Type} [DecidableEq I] [Field K] {j : ℕ}
  {V : I → Submodule K (Matrix (Fin j) (Fin j) K)}
  {l : List I} {F : Finset I} {d : Inspect I}

theorem Exact.pool_spec (h : d.Exact V F) (hl : l.toFinset = F) (hk : j ≤ 4)
    (hm : 177 ≤ F.card) (hd : ∀ i ∈ F, 2 ≤ finrank K (V i))
    (hc : ∀ i ∈ F, ∀ e ∈ F, i ≠ e → ∀ a ∈ V i, ∀ b ∈ V e, Commute a b) :
    let H := (d.pool l).toFinset
    H ⊆ F ∧ 162 ≤ H.card ∧ finrank K (blockAlgebra V H) ≤ 5 ∧
      ∀ i ∈ H, ∀ a ∈ V i, ∀ b ∈ blockAlgebra V F, Commute a b := by
  intro H
  have hR : finrank K (Matrix (Fin j) (Fin j) K) ≤ 16 := by
    rw [finrank_matrix,finrank_self,Nat.mul_one,Fintype.card_fin]
    exact Nat.mul_le_mul hk hk
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < F.card by omega)
  let : Nontrivial (Matrix (Fin j) (Fin j) K) :=
    finrank_pos_iff.mp ((show 0 < 2 by decide).trans_le ((hd i hi).trans (V i).finrank_le))
  obtain ⟨D,hD,hN,hc',_⟩ := retain_commuting V F hc
  have he (i : I) : i ∈ H ↔ i ∈ F ∧ d.central i = true := by
    rw [← hl,List.mem_toFinset,List.mem_toFinset,pool,List.mem_filter]
  have hs : H ⊆ F := fun i hi => ((he i).mp hi).1
  have ht : D ⊆ H := by
    intro i hi
    exact (he i).mpr ⟨hD hi,(h.central i (hD hi)).mpr
      fun a ha b hb => hc' _ hi _ ha b (le_blockAlgebra V (hD hi) hb)⟩
  have hx (i) (hi : i ∈ H) (a) (ha : a ∈ V i) (b) (hb : b ∈ blockAlgebra V F) :
      Commute a b := by
    apply commute_blockAlgebra V hb
    intro e hE x hx
    by_cases hu : i = e
    · subst e
      exact (h.central i hE).mp ((he i).mp hi).2 a ha x hx
    exact hc i (hs hi) e hE hu a ha x hx
  have hy : ∀ a ∈ blockAlgebra V H, ∀ b ∈ blockAlgebra V H, Commute a b := by
    intro a ha b hb
    exact commute_blockAlgebra V hb (fun i hi x hh => (hx _ hi _ hh _ (blockAlgebra_mono V hs ha)).symm)
  exact ⟨hs,le_trans (by omega : 162 ≤ D.card) (card_le_card ht),
    (matrix_subalgebra_bound _ hy (by simpa using hk)).1,hx⟩

theorem Exact.uniform (h : d.Exact V F) (hl : l.toFinset = F) (hn : l.Nodup) (hk : j ≤ 4)
    (hm : 177 ≤ F.card) (hu : ∀ i ∈ F, 1 ∈ V i) (hd : ∀ i ∈ F, 2 ≤ finrank K (V i))
    (hc : ∀ i ∈ F, ∀ e ∈ F, i ≠ e → ∀ a ∈ V i, ∀ b ∈ V e, Commute a b) :
    let z := d.extract l
    z.1 ⊆ F ∧ z.1.card ≤ 4 ∧ z.2.Nodup ∧ d.dim z.1 = finrank K (blockAlgebra V z.1) ∧
      UniformFamily V F z.2.toFinset (blockAlgebra V z.1) := by
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < F.card by omega)
  let : Nontrivial (Matrix (Fin j) (Fin j) K) :=
    finrank_pos_iff.mp ((show 0 < 2 by decide).trans_le ((hd i hi).trans (V i).finrank_le))
  let H := (d.pool l).toFinset
  let G := d.best (d.pool l)
  let J := (d.selected (d.pool l) G).toFinset
  let A := blockAlgebra V G
  obtain ⟨hs,hN,hc',hx⟩ := h.pool_spec hl hk hm hd hc
  have hn' : (d.pool l).Nodup := hn.filter _
  obtain ⟨ho,hmin⟩ := h.best_mem hs hn' hN hc'
  obtain ⟨hg,hg4,he⟩ := (h.option hs hn').mp ho
  obtain ⟨hj,hcard,hle⟩ := h.selected hs hn' ho
  have hAH : A ≤ blockAlgebra V H := blockAlgebra_mono V hg
  have h5 : finrank K A ≤ 5 := (Submodule.finrank_mono
    (Subalgebra.toSubmodule.monotone hAH)).trans hc'
  have h2 : 2 ≤ finrank K A := he.two_le V (fun _ hi => hd _ (hs hi))
  have hmin' (B : Subalgebra K (Matrix (Fin j) (Fin j) K)) (hb : B ≤ A) :=
    hmin B ((Submodule.finrank_mono (Subalgebra.toSubmodule.monotone hb)).trans h5)
  have heq : blockAlgebra V J = A := blockAlgebra_eq_of_minimal V hmin' hj hcard hle
  have hcomm (a) (ha : a ∈ blockAlgebra V F) (b) (hb : b ∈ A) : Commute a b :=
    commute_blockAlgebra V (hAH hb) fun _ hi _ hx' => (hx _ hi _ hx' a ha).symm
  have hAF : A ≤ blockAlgebra V F := hAH.trans (blockAlgebra_mono V hs)
  refine ⟨hg.trans hs,hg4,(hn'.filter _).take,h.dim _ (hg.trans hs) hg4,hj.trans hs,
    hcard,h2,h5,hle,fun _ ha => hcomm _ (hAF ha),
    fun _ hi _ ha => hcomm _ (le_blockAlgebra V hi ha), heq, ?_, ?_⟩
  · obtain ⟨E,he,hsize,hgen⟩ := few_generators V J
    rw [heq] at hsize hgen
    exact ⟨E,he,by omega,hgen⟩
  · intro xs hnodup hxs hlen
    have hxh (i) (hi : i ∈ xs) := hj (hxs _ hi)
    have hxf (i) (hi : i ∈ xs) := hs (hxh _ hi)
    exact productSpan_eq_of_minimal V h5 hmin' xs hnodup hlen hxh
      (fun _ hi => hle _ (hxs _ hi)) (fun _ hi => hu _ (hxf _ hi)) (fun _ hi => hd _ (hxf _ hi))
      (fun _ hi _ hj hne => hc _ (hxf _ hi) _ (hxf _ hj) hne)

end Inspect
end TTOrder.Prepare
