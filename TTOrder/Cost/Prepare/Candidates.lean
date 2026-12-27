module

public import TTOrder.Cost.Prepare.Pivot
public import Mathlib.Data.List.MinMax

/-! List enumeration for the small generating families. A slot is
either empty or an index, so all ordered choices fit in four slots. -/

@[expose] public section
namespace TTOrder.Prepare
open Finset Product Module

variable {I : Type} [DecidableEq I]

def slots (l : List I) : ℕ → List (Finset I)
  | 0 => [∅]
  | t+1 =>
    let s := slots l t
    s ++ l.flatMap fun i => s.map (insert i)

theorem slots_length (l : List I) (t : ℕ) :
    (slots l t).length = (l.length+1)^t := by
  induction t with
  | zero => simp [slots]
  | succ t ih =>
    simp [slots,List.length_flatMap,ih,pow_succ]
    ring

theorem mem_slots (l : List I) (G : Finset I) (t : ℕ) :
    G ∈ slots l t ↔ G ⊆ l.toFinset ∧ G.card ≤ t := by
  induction t generalizing G with
  | zero =>
    simp only [slots,List.mem_singleton,Nat.le_zero,card_eq_zero]
    exact ⟨fun he => ⟨he.symm ▸ empty_subset _,he⟩, And.right⟩
  | succ t ih =>
    rw [slots,List.mem_append,List.mem_flatMap]
    constructor
    · rintro (h|⟨i,hi,h⟩)
      · exact ⟨((ih G).mp h).1,((ih G).mp h).2.trans (Nat.le_succ _)⟩
      obtain ⟨H,hH,rfl⟩ := List.mem_map.mp h
      obtain ⟨h₁,h₂⟩ := (ih H).mp hH
      exact ⟨insert_subset (List.mem_toFinset.mpr hi) h₁,
        (card_insert_le _ _).trans (Nat.succ_le_succ h₂)⟩
    · rintro ⟨hg,hc⟩
      rcases G.eq_empty_or_nonempty with he|⟨i,hi⟩
      · exact Or.inl ((ih G).mpr ⟨hg,by simp [he]⟩)
      refine Or.inr ⟨i,List.mem_toFinset.mp (hg hi),List.mem_map.mpr
        ⟨G.erase i,(ih _).mpr ⟨(erase_subset _ _).trans hg,?_⟩,insert_erase hi⟩⟩
      exact Nat.le_of_succ_le_succ ((card_erase_add_one hi).trans_le hc)

def enumerate (w : List I) (F : Finset (Finset I)) :=
  ((w.filter (fun i => i ∈ F.biUnion id)).map fun i =>
    (F.filter (fun B => i ∈ B)).biUnion id).dedup

theorem enumerate_length (w : List I) (F : Finset (Finset I)) :
    (enumerate w F).length ≤ w.length := by
  unfold enumerate
  apply (List.dedup_sublist _).length_le.trans
  rw [List.length_map]
  exact List.length_filter_le _ _

theorem enumerate_blocks [Fintype I] {h : Test I} {L R S : Finset I} {w : List I}
    (hw : w.toFinset = univ) :
    (enumerate w (Product.blocks h L R S)).toFinset = Product.blocks h L R S := by
  let F := Product.blocks h L R S
  have hb (B : Finset I) (hB : B ∈ F) (i : I) (hi : i ∈ B) :
      (F.filter (fun E => i ∈ E)).biUnion id = B := by
    ext u
    constructor
    · intro hx
      obtain ⟨E,he,hu⟩ := mem_biUnion.mp hx
      obtain ⟨hE,hie⟩ := mem_filter.mp he
      rw [(block_eq hB hi).trans (block_eq hE hie).symm]
      exact hu
    · exact fun hu => mem_biUnion.mpr ⟨B,mem_filter.mpr ⟨hB,hi⟩,hu⟩
  ext B
  rw [List.mem_toFinset,enumerate,List.mem_dedup,List.mem_map]
  constructor
  · rintro ⟨i,hi,rfl⟩
    obtain ⟨E,he,hi⟩ := mem_biUnion.mp (of_decide_eq_true (List.mem_filter.mp hi).2)
    rw [hb E he i hi]
    exact he
  · intro hB
    obtain ⟨i,hi⟩ := block_nonempty hB
    refine ⟨i,List.mem_filter.mpr ⟨List.mem_toFinset.mp ?_,?_⟩,hb B hB i hi⟩
    · rw [hw]; exact mem_univ _
    · exact decide_eq_true (mem_biUnion.mpr ⟨B,hB,hi⟩)

end TTOrder.Prepare
