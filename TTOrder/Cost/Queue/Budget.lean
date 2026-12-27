module

public import TTOrder.Cost.Queue.Rows

/-! Count the raw proposals, including repeated words and both
orientations. This is separate from the common-type trial bound. -/

@[expose] public section
namespace TTOrder.Queue
open Finset Search Product Module

theorem flat_bound {X Y : Type} (l : List X) (f : X → List Y) (n : ℕ)
    (h : ∀ x ∈ l, (f x).length ≤ n) : (l.flatMap f).length ≤ l.length * n := by
  induction l with
  | nil => simp
  | cons x l ih =>
    rw [List.flatMap_cons,List.length_append,List.length_cons,Nat.succ_mul,Nat.add_comm]
    exact Nat.add_le_add (ih fun _ hm => h _ (List.mem_cons_of_mem _ hm)) (h x List.mem_cons_self)

theorem fill_bound {l : Batch} {a : Word → Row} (q : ℕ)
    (ha : ∀ B ∈ l, (pool (a B)).length ≤ q) {Z : Word} (hz : Z ∈ l) (w : Word) :
    (fill l a Z w).length ≤ l.length * ((w.length+1) * (q*q)) := by
  apply flat_bound
  intro B hb
  refine (flat_bound _ _ (q*q) ?_).trans (by rw [List.length_range])
  intro i _
  refine (flat_bound _ _ q ?_).trans (Nat.mul_le_mul_right q (ha B hb))
  intro u _
  rw [List.length_map]
  exact ha Z hz

variable {I K : Type} [DecidableEq I] [Fintype I] [Field K] {n : I → ℕ}
  {v : View I} {T : Tensor K n} {L R S : Finset I} {m : Memo I}
  {F : Finset (Finset I)} {p : Pivot T (outer T L R S) Sᶜ (cutRank T S)}
  {A : Subalgebra K (Matrix (Fin (cutRank T S)) (Fin (cutRank T S)) K)}
  {hf : UniformFamily p.V (family T L R S) F A} {l : Batch} {a : Word → Row}

theorem Rated.proposals (ha : Rated v hf m a) (hl : Lists l v F) (hd : finrank K A ≤ 3)
    (s w : Word) :
    ((restore s l a).lift w).length ≤ (if finrank K A = 2 then 735 else 900) * (w.length+1) := by
  have hp : F.Nonempty := card_pos.mp (by rw [hf.card]; unfold familySize; split_ifs <;> decide)
  obtain ⟨Z,hz,he,_⟩ := hl.maximizer hp a
  simp only [restore,he]
  apply (fill_bound (if finrank K A = 2 then 7 else 5) _ (hl.mem_key.mpr hz) w).trans
  · rw [hl.length,hf.card]
    have hmin : 2 ≤ finrank K A := hf.lower
    unfold familySize
    split_ifs <;> omega
  · intro y hy
    obtain ⟨B,hb,rfl⟩ := hl.decode hy
    exact ha.2.2 B hb

end TTOrder.Queue
