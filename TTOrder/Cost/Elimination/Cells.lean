module

public import TTOrder.Cost.Elimination.Word

/-! In a pivot step the quotient and the product are transient, so
a bound for the next work matrix alone does not cover them. -/

@[expose] public section
namespace TTOrder.Elimination

open Height Encoding

variable {x y : ℚ} {a b : ℕ}

theorem sized (hx : (rationals.put x).length ≤ a) :
    x.den ≤ 2^a ∧ Cleared x.den a x :=
  ⟨(size_entry x).1.trans (Nat.pow_le_pow_right (by decide) hx),(size_entry x).2.mono hx⟩

theorem div_size (hx : (rationals.put x).length ≤ a)
    (hy : (rationals.put y).length ≤ b) (hn : y ≠ 0) :
    (rationals.put (x/y)).length ≤ 4*(a+b)+11 := by
  obtain ⟨dx,nx⟩ := sized hx
  obtain ⟨dy,ny⟩ := sized hy
  have h₁ := nx.mul (cleared_unit dy)
  have h₂ := (cleared_unit dx).mul ny
  rw [mul_one] at h₁
  rw [one_mul] at h₂
  exact ratio_word h₁ h₂ (Nat.mul_pos x.den_pos y.den_pos) hn

theorem mul_size (hx : (rationals.put x).length ≤ a)
    (hy : (rationals.put y).length ≤ b) :
    (rationals.put (x*y)).length ≤ 4*(a+b)+11 := by
  obtain ⟨dx,nx⟩ := sized hx
  obtain ⟨dy,ny⟩ := sized hy
  have hd : x.den * y.den ≤ 2^(a+b) := by rw [pow_add]; exact Nat.mul_le_mul dx dy
  exact ((nx.mul ny).word (Nat.mul_pos x.den_pos y.den_pos) hd).trans (by omega)

def divBits (m : ℕ) := 4*(m+m)+11

def mulBits (m : ℕ) := 4*(divBits m + m)+11

variable {X L : Type} [DecidableEq X] [Fintype X] {D m : ℕ}
  {W : List (Work ℚ X L)} {cols : List X}

/-- Both the transient arithmetic operands and the resulting cell of
every pivot update, over all states of the run. -/
theorem update_sizes {B : List (Record ℚ X L)} (ha : ∀ x ∈ B, good D m x.1)
    (hd : 0 < D) (hs : D ≤ 2^m) (t : During cols (B.map start) W)
    {i : X} {u v : Work ℚ X L} (he : choose i W = some u) (hv : v ∈ W) (k : X) :
    let H := workBits (Fintype.card X) m
    let a := v.1 i / u.1 i
    (rationals.put a).length ≤ divBits H ∧
      (rationals.put (a * u.1 k)).length ≤ mulBits H ∧
      (rationals.put (v.1 k - a * u.1 k)).length ≤ H := by
  obtain ⟨hu,hn⟩ := choose_some he
  obtain ⟨_,_,h⟩ := t.stage (initial ha)
  have hh := div_size (work_word h hd hs hv i) (work_word h hd hs hu i) hn
  exact ⟨hh,mul_size hh (work_word h hd hs hu k),
    work_word (h.update he) hd hs (v := clear i u v) (List.mem_map.mpr ⟨v,hv,rfl⟩) k⟩

end TTOrder.Elimination
