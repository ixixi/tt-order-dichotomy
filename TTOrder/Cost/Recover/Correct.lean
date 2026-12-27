module

public import TTOrder.Cost.Recover.Build

/-! The concrete reconstruction attains every positive cut rank,
with a width-one representation of the zero tensor. -/

@[expose] public section
namespace TTOrder.Recover
open Finset Encoding

variable {I K : Type} [DecidableEq I] [Fintype I] [Field K] [DecidableEq K]
  {n : I → ℕ} {w v : List I} {p b : ℕ} {J : Finset I}
  (z : Coord n) (C : Train K n w 1)

omit [DecidableEq I] [Fintype I] [DecidableEq K] in
theorem zeros (n : I → ℕ) (v : List I) {P : K → Prop} (hp : P 0) :
    ∀ x ∈ coefficients (Train.zeros (K := K) (n := n) v), P x := by
  induction v with
  | nil => simp [Train.zeros,coefficients]
  | cons i v ih =>
    intro x hx
    rw [Train.zeros,coefficients,List.mem_append] at hx
    rcases hx with hx|hx
    · exact listed _ (fun _ _ _ => hp) x hx
    exact ih x hx

theorem correct (hn : w.Nodup) (hw : w.toFinset = univ)
    (hb : 1 ≤ b) (hv : v ≠ []) (hf : Fits C.eval b v)
    {P : K → Prop} (he : ∀ x, P (C.eval x))
    (hc : ∀ (S : Finset I) (F : Frame n), F.r ≤ b → (F.matrix S C.eval).det ≠ 0 →
      ∀ l k, P (coords F S C.eval l k)) :
    let U := (recover z C b v hv).1
    U.eval = C.eval ∧ U.Bounded b ∧
    (∀ t ≤ v.length, U.bond t = max 1 (cutRank C.eval (v.take t).toFinset)) ∧
    ∀ x ∈ coefficients U, P x := by
  have hk := (walk_univ_iff C.eval hb).mpr hf
  have ht := SweepWork.cut_decision C ∅ hn hw 1
  rw [recover]
  dsimp only
  split
  next h =>
    have nz : C.eval ≠ 0 := by
      have h1 := ht.mp h
      intro hz
      rw [hz,cutRank_zero] at h1
      omega
    let a : Fin 1 → Cells n ∅ := fun _ i => (notMem_empty _ i.property).elim
    obtain ⟨he',hr,hc'⟩ := build_spec z C hn hw nz a hv hk he hc
    have hs (t : ℕ) (h : t ≤ v.length) :
        (build z C b a v hv).1.bond t = cutRank C.eval (v.take t).toFinset := by
      rcases Nat.eq_zero_or_pos t with rfl|hp
      · simp only [Train.bond,List.take_zero,List.toFinset_nil]
        exact le_antisymm (cutRank_pos nz _) (cutRank_empty_le_one C.eval)
      simpa [cutAt] using hr t hp h
    refine ⟨?_,?_,?_,hc'⟩
    · funext x
      change (build z C b a v hv).1.run x 0 0 = _
      rw [he']
      congr 1
    · intro t h
      exact ⟨(cutRank_pos nz _).trans_eq (hs t h).symm,(hs t h).trans_le
        (by simpa [cutAt] using hk.2.2.2 t h)⟩
    intro t h
    exact (hs t h).trans (max_eq_right (cutRank_pos nz _)).symm
  next h =>
    have hz : C.eval = 0 := by
      by_contra hne
      exact h (ht.mpr (cutRank_pos hne _))
    refine ⟨(Train.zeros_eval hv).trans hz.symm,?_,?_,zeros n v ?_⟩
    · intro t _
      rw [Train.zeros_bond]
      exact ⟨Nat.zero_lt_one,hb⟩
    · intro t _
      rw [Train.zeros_bond,hz,cutRank_zero,max_eq_left (Nat.zero_le _)]
    simpa [hz] using he z

theorem recovers (hn : w.Nodup) (hw : w.toFinset = univ)
    (hb : 1 ≤ b) (hv : v ≠ []) (hf : Fits C.eval b v) :
    let U := (recover z C b v hv).1
    U.eval = C.eval ∧ U.Bounded b ∧
      ∀ t ≤ v.length, U.bond t = max 1 (cutRank C.eval (v.take t).toFinset) := by
  obtain ⟨he,hu,hr,_⟩ := correct z C hn hw hb hv hf (P := fun _ => True)
    (fun _ => trivial) (by intros; trivial)
  exact ⟨he,hu,hr⟩

end TTOrder.Recover
