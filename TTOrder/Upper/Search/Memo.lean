module

public import TTOrder.Upper.Search
public import TTOrder.Upper.Strong

/-! An interior is a key, independent of the pair of exterior groups.
Read a stored answer in the requested orientation. Reversal also
transports failure. -/

@[expose] public section
namespace TTOrder.Search

open Finset Selection
variable {I K : Type} [Fintype I] [DecidableEq I] [Field K]
  {n : I → ℕ} {T : Tensor K n} {B X Y : Finset I}

structure Interval (I : Type) where
  left : Finset I
  right : Finset I
  plan : Finset I → Node I

abbrev Memo (I : Type) := Finset I → Interval I

def Usable (T : Tensor K n) (B : Finset I) :=
  StrongSide T 2 B ∧ ∃ X Y, RankBoundary T 2 B X Y

def Saved (T : Tensor K n) (B : Finset I) (v : Interval I) :=
  RankBoundary T 2 B v.left v.right ∧ BoundedTable T v.left v.rightᶜ 180 v.plan

def Ready (T : Tensor K n) (m : Memo I) (t : ℕ) :=
  ∀ B : Finset I, B.card < t → Usable T B → Saved T B (m B)

noncomputable def Interval.ask (v : Interval I) (r : Finset I → ℕ) (X Y : Finset I) :=
  let o := run r v.left v.rightᶜ v.plan
  if (v.left ∩ X).Nonempty ∧ (v.right ∩ Y).Nonempty then o else o.map List.reverse

theorem Saved.read {v : Interval I} (h : Saved T B v)
    (single : ∀ i j, SameComponent T i j) (g : RankBoundary T 2 B X Y) :
    Correct (cutRank T) X Yᶜ (v.ask (cutRank T) X Y) := by
  have hl : LinkedAt T 2 := linked_two single
  have he := aligned_boundary (b := 4) h.1 g hl
  have hc := h.2.1.result
  unfold Interval.ask
  dsimp only
  split
  · rename_i hn
    exact ⟨fun _ hw => h.1.move g hl hn.1 hn.2 (hc.1 _ hw), hc.2.trans (not_congr he)⟩
  · rename_i hn
    obtain ⟨hl',hr'⟩ := (h.1.align g).resolve_left hn
    refine ⟨fun w hw => ?_,Option.map_eq_none_iff.trans (hc.2.trans (not_congr he))⟩
    obtain ⟨u,hu,rfl⟩ := Option.map_eq_some_iff.mp hw
    simpa only [compl_compl] using
      walk_reverse (h.1.move g.reverse hl hl' hr' (hc.1 u hu)) (cutRank_compl T)

theorem ready_exists [Infinite K] (ht : T ≠ 0) (single : ∀ i j, SameComponent T i j) :
    ∃ m : Memo I, ∀ t, Ready T m t := by
  classical
  have save (B : Finset I) : ∃ v : Interval I, Usable T B → Saved T B v := by
    by_cases h : Usable T B
    · obtain ⟨X,Y,g⟩ := h.2
      obtain ⟨a,ha,_⟩ := solve_interior ht single g
      exact ⟨⟨X,Y,a⟩,fun _ => ⟨g,ha⟩⟩
    exact ⟨⟨∅,∅,fun _ => stop _⟩,fun hb => (h hb).elim⟩
  choose m hm using save
  exact ⟨m,fun _ B _ => hm B⟩

def entries (v : Interval I) :=
  ∑ t ∈ range (v.rightᶜ.card+1), (layer v.plan v.rightᶜ t).card

/-- Account only for the interiors requested, irrespective of how
many boundary pairs refer to each of them. -/
theorem total_entries {m : Memo I} {a : Finset I → Node I}
    (h : BoundedTable T ∅ univ 182 a)
    (S : Finset (Finset I)) (hs : ∀ B ∈ S, StrongSide T 2 B)
    (hm : ∀ B ∈ S, Saved T B (m B)) :
    (∑ t ∈ range ((univ : Finset I).card+1), (layer a univ t).card) +
      ∑ B ∈ S, entries (m B) ≤
    tableBound (Fintype.card I) 182 + (4 * Fintype.card I - 6) * tableBound (Fintype.card I) 180 := by
  refine Nat.add_le_add h.entries ?_
  apply (sum_le_sum (s := S) (g := fun _ => tableBound (Fintype.card I) 180)
    (fun B hb => (hm B hb).2.entries)).trans
  rw [sum_const,smul_eq_mul]
  exact Nat.mul_le_mul_right _ (strong_count S hs)

end TTOrder.Search
