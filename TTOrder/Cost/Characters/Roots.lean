module

public import TTOrder.Cost.Characters.Chart
public import Mathlib.Data.Rat.Sqrt
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! Solve t² = c + d t in the original field. The rational
candidate calculation takes two integer square roots and checks
the original equation, so nonsquares contribute no roots. -/

@[expose] public section
namespace TTOrder.Characters

variable {K : Type} [Field K]

structure Exact (roots : K × K → List K) : Prop where
  mem (c : K × K) (t : K) : t ∈ roots c ↔ IsRoot c t
  nodup (c : K × K) : (roots c).Nodup

theorem Exact.length {roots : K × K → List K} (h : Exact roots) (c : K × K) :
    (roots c).length ≤ 2 := by
  by_cases he : roots c = []
  · simp [he]
  obtain ⟨r,hr⟩ := List.exists_mem_of_ne_nil _ he
  have hs : roots c ⊆ [r,c.2-r] := by
    intro t ht
    have a := (h.mem c t).mp ht
    have b := (h.mem c r).mp hr
    have e : (t-r) * (t-(c.2-r)) = 0 := by
      calc
        _ = (t*t - (c.1+c.2*t)) - (r*r - (c.1+c.2*r)) := by ring
        _ = 0 := by rw [a,b]; ring
    simpa only [List.mem_cons,List.not_mem_nil,or_false,sub_eq_zero] using
      (mul_eq_zero.mp e)
  exact (h.nodup _).length_le_of_subset hs

noncomputable def finiteRoots (K : Type) [Field K] [Fintype K] [DecidableEq K]
    (c : K × K) : List K :=
  Finset.univ.toList.filter fun t => decide (t*t = c.1+c.2*t)

theorem finite_exact (K : Type) [Field K] [Fintype K] [DecidableEq K] :
    Exact (finiteRoots K) where
  mem c t := by simp [finiteRoots,IsRoot]
  nodup c := (Finset.nodup_toList _).filter _

def candidate (c : ℚ × ℚ) : List ℚ :=
  let y := Rat.sqrt (c.2*c.2+4*c.1)
  let x := (c.2+y)/2
  let z := (c.2-y)/2
  if decide (x = z) then [x] else [x,z]

def rationalRoots (c : ℚ × ℚ) : List ℚ :=
  (candidate c).filter fun t => decide (t*t = c.1+c.2*t)

theorem rational_exact : Exact rationalRoots where
  mem c t := by
    simp only [rationalRoots,List.mem_filter,decide_eq_true_eq,IsRoot]
    refine ⟨And.right,fun h => ⟨?_,h⟩⟩
    have hd : c.2*c.2+4*c.1 = (2*t-c.2)*(2*t-c.2) := by linarith
    have hor : t = (c.2+|2*t-c.2|)/2 ∨ t = (c.2-|2*t-c.2|)/2 := by
      rcases le_total 0 (2*t-c.2) with h'|h'
      · left; rw [abs_of_nonneg h']; ring
      · right; rw [abs_of_nonpos h']; ring
    simp only [candidate,hd,Rat.sqrt_eq,decide_eq_true_eq]
    split
    · rename_i he
      simp only [List.mem_singleton]
      exact hor.elim id (fun h' => h'.trans he.symm)
    · simpa only [List.mem_cons,List.not_mem_nil,or_false] using hor
  nodup c := by
    apply List.Nodup.filter
    simp only [candidate,decide_eq_true_eq]
    split <;> simp_all

end TTOrder.Characters
