module

public import TTOrder.Upper.Search.Size

/-! Tabulate the reached nodes by increasing target size. Each entry
uses only earlier entries, including stored failures. -/

@[expose] public section
namespace TTOrder.Search

open Finset

variable {I : Type} [Fintype I] [DecidableEq I] {a : Finset I → Node I}
  {r : Finset I → ℕ} {J G : Finset I}

def layer (a : Finset I → Node I) (G : Finset I) (t : ℕ) :=
  (reached a G G.card).filter fun S => S.card = t

noncomputable def cache (r : Finset I → ℕ) (J G : Finset I) (a : Finset I → Node I) :
    ℕ → Table I
  | 0 => fun _ => none
  | t + 1 =>
    let f := cache r J G a t
    fun S => if S ∈ layer a G t then lookup r J S (a S) f else f S

noncomputable def run (r : Finset I → ℕ) (J G : Finset I) (a : Finset I → Node I) :=
  cache r J G a (G.card+1) G

namespace Schedule

variable (h : Schedule r J G a)
include h

theorem entry {S : Finset I} (hs : S ∈ reached a G G.card) {t : ℕ} (ht : S.card < t) :
    Correct r J S (cache r J G a t S) := by
  induction t generalizing S with
  | zero => omega
  | succ t ih =>
    rw [cache]
    dsimp only
    by_cases he : S.card = t
    · rw [ite_eq_left (show S ∈ layer a G t from mem_filter.mpr ⟨hs,he⟩)]
      apply lookup_correct (h.valid hs)
      intro Y hy
      exact ih (h.closed hs hy) ((card_lt_card ((h.valid hs).smaller Y hy).2).trans_eq he)
    · rw [ite_eq_right (show S ∉ layer a G t from fun hm => he (mem_filter.mp hm).2)]
      exact ih hs (by omega)

theorem result : Correct r J G (run r J G a) :=
  h.entry (reached_root a G _) (Nat.lt_succ_self _)

theorem tested {S : Finset I} (hs : S ∈ reached a G G.card) :
    let f := cache r J G a S.card
    (candidates (a S) f).card ≤ Fintype.card I * (72 * (Fintype.card I + 1)) + 1 ∧
    ∀ u ∈ candidates (a S) f, u.length ≤ 3 * Fintype.card I := by
  apply candidates_bound (h.valid hs)
  intro Y hy
  exact h.entry (h.closed hs hy) (card_lt_card ((h.valid hs).smaller Y hy).2)

theorem visits : ∑ t ∈ range (G.card + 1), (layer a G t).card = (reached a G G.card).card := by
  have he : (range (G.card + 1)).biUnion (layer a G) = reached a G G.card := by
    ext S
    simp only [mem_biUnion,layer,mem_filter,mem_range]
    constructor
    · exact fun ⟨_,_,hm,_⟩ => hm
    · intro hs
      exact ⟨_,Nat.lt_succ_of_le (card_le_card (h.inside hs).2),hs,rfl⟩
  apply Eq.trans _ (congrArg Finset.card he)
  refine (card_biUnion ?_).symm
  intro t _ u _ hne
  exact disjoint_left.mpr fun _ ht hu =>
    hne ((mem_filter.mp ht).2.symm.trans (mem_filter.mp hu).2)

end Schedule
end TTOrder.Search
