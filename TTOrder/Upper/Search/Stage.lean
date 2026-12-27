module

public import TTOrder.Upper.Search.Rule

/-! Induct first on the size of the interior, then on target size.
A stage installs only new intervals and preserves all previous answers. -/

@[expose] public section
namespace TTOrder.Search

open Finset
variable {I K : Type} [Fintype I] [DecidableEq I] [Field K]
  {n : I → ℕ} {T : Tensor K n} {J G B : Finset I} {m : Memo I} {k t : ℕ}

def Program (T : Tensor K n) (m : Memo I) (J G : Finset I)
    (k : ℕ) (a : Finset I → Node I) :=
  J ⊆ G ∧ ∀ S, J ⊆ S → S ⊆ G → Rule T m J Gᶜ S k (a S)

def Install (T : Tensor K n) (m : Memo I) (B : Finset I) (v : Interval I) :=
  RankBoundary T 2 B v.left v.right ∧ Program T m v.left v.rightᶜ 2 v.plan

inductive Stage (T : Tensor K n) : ℕ → Memo I → Prop
  | start : Stage T 0 (fun _ => ⟨∅,∅,fun _ => stop _⟩)
  | next {t : ℕ} {m v : Memo I} (old : Stage T t m)
      (keep : ∀ B : Finset I, B.card ≠ t → v B = m B)
      (install : ∀ B : Finset I, B.card = t → Usable T B → Install T m B (v B)) :
      Stage T (t+1) v

variable [Infinite K]

theorem program_exists (single : ∀ i j, SameComponent T i j) (hj : J ⊆ G)
    (hk : 4 ≤ partialRank T J Gᶜ + k) (m : Memo I) : ∃ a, Program T m J G k a := by
  have aux (S : Finset I) : ∃ u, J ⊆ S → S ⊆ G → Rule T m J Gᶜ S k u := by
    by_cases h : J ⊆ S ∧ S ⊆ G
    · obtain ⟨u,hu⟩ := rule_exists single h.1 (disjoint_compl_right.mono_left h.2) hk m
      exact ⟨u,fun _ _ => hu⟩
    exact ⟨stop I,fun hj hs => (h ⟨hj,hs⟩).elim⟩
  choose a ha using aux
  exact ⟨a,hj,ha⟩

theorem Program.bounded {a : Finset I → Node I} (h : Program T m J G k a)
    (ht : T ≠ 0) (single : ∀ i j, SameComponent T i j)
    (hm : Ready T m (G \ J).card) : BoundedTable T J G (k+k+176) a := by
  have aux (S : Finset I) (hj : J ⊆ S) (hs : S ⊆ G) :=
    (h.2 S hj hs).sound ht single hj (fun B hb =>
      hm B (lt_of_lt_of_le hb (card_le_card (sdiff_subset_sdiff hs (Subset.refl J)))))
  have ha : Schedule (cutRank T) J G a := ⟨h.1,fun S hj hs => (aux S hj hs).1⟩
  refine ⟨ha,key_bound T J Gᶜ k _ ?_⟩
  intro S hs
  obtain ⟨hr,hf⟩ := mem_filter.mp hs
  exact (aux S (ha.inside hr).1 (ha.inside hr).2).2 hf

theorem stages_exist (single : ∀ i j, SameComponent T i j) (t : ℕ) :
    ∃ m, Stage T t m := by
  classical
  induction t with
  | zero => exact ⟨_,.start⟩
  | succ t ih =>
    obtain ⟨m,hm⟩ := ih
    have aux (B : Finset I) : ∃ v, (B.card ≠ t → v = m B) ∧
        (B.card = t → Usable T B → Install T m B v) := by
      by_cases h : B.card = t ∧ Usable T B
      · obtain ⟨X,Y,g⟩ := h.2.2
        have hj : X ⊆ Yᶜ := fun _ hi => mem_compl.mpr (disjoint_left.mp g.disjoint hi)
        have hk : 4 ≤ partialRank T X (Yᶜ)ᶜ + 2 := by
          rw [compl_compl]
          have := linked_two single g.left g.right g.disjoint
          omega
        obtain ⟨a,ha⟩ := program_exists single hj hk m
        exact ⟨⟨X,Y,a⟩,fun hn => (hn h.1).elim,fun _ _ => ⟨g,ha⟩⟩
      exact ⟨m B,fun _ => rfl,fun he hb => (h ⟨he,hb⟩).elim⟩
    choose v hv using aux
    exact ⟨v,.next hm (fun B => (hv B).1) (fun B => (hv B).2)⟩

theorem Stage.ready (h : Stage T t m) (ht : T ≠ 0)
    (single : ∀ i j, SameComponent T i j) : Ready T m t := by
  induction h with
  | start => exact fun _ h => (Nat.not_lt_zero _ h).elim
  | @next t m v _ keep install ih =>
    intro B hb hu
    by_cases he : B.card = t
    · obtain ⟨g,hp⟩ := install B he hu
      exact ⟨g,hp.bounded ht single (by rw [g.diff,he]; exact ih)⟩
    rw [keep _ he]
    exact ih B (by omega) hu

def Built (T : Tensor K n) (m : Memo I) (a : Finset I → Node I) :=
  Stage T (Fintype.card I) m ∧ Program T m ∅ univ 3 a

theorem root_exists (ht : T ≠ 0) (single : ∀ i j, SameComponent T i j) :
    ∃ m a, Built T m a := by
  obtain ⟨m,hm⟩ := stages_exist single (Fintype.card I)
  obtain ⟨a,ha⟩ := program_exists single (empty_subset (univ : Finset I))
    (k := 3) (by simp [partialRank_empty ht]) m
  exact ⟨m,a,hm,ha⟩

theorem Built.sound {a : Finset I → Node I} (h : Built T m a) (ht : T ≠ 0)
    (single : ∀ i j, SameComponent T i j) :
    BoundedTable T ∅ univ 182 a ∧ OrderAnswer T 4 (run (cutRank T) ∅ univ a) := by
  have ha := h.2.bounded ht single (by simpa using h.1.ready ht single)
  have hc := ha.1.result
  exact ⟨ha,fun w hw => (walk_univ_iff _ (by decide)).mp (hc.1 w hw),
    hc.2.trans (not_congr (reach_univ_iff _ (by decide)))⟩

end TTOrder.Search
