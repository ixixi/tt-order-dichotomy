module

public import TTOrder.Clock.Encode.Item

/-! Process a bin in increasing order of item IDs. At each ID the
clock position is twice the weight already used in the current bin. -/

@[expose] public section
namespace TTOrder.Encode

variable {I : Instance} (b : Item I → Bin I)

def earlier (m : ℕ) := Finset.univ.filter fun i => (b i).val < m

def withinBin (j : Bin I) (n : ℕ) := Finset.univ.filter fun i => b i = j ∧ i.val < n

def weight (j : Bin I) (n : ℕ) := ∑ i ∈ withinBin b j n, I.a i

def passed (j : Bin I) (n : ℕ) := earlier b j.val ∪ withinBin b j n

theorem weight_le (hp : Packing I b) (j : Bin I) (n : ℕ) : weight b j n ≤ I.B := by
  have hall : ∑ i ∈ Finset.univ.filter (fun i => b i = j), I.a i = I.B := by
    rw [Finset.sum_filter]
    exact hp j
  rw [← hall]
  refine Finset.sum_le_sum_of_subset ?_
  intro i hi
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2.1⟩

theorem within_next (j : Bin I) (i : Item I) (he : b i = j) :
    withinBin b j (i.val + 1) = insert i (withinBin b j i.val) := by
  ext x
  by_cases hx : x = i
  · simp [withinBin, hx, he]
  · have := mt Fin.ext hx
    simp [withinBin, hx]
    omega

theorem within_skip (j : Bin I) (i : Item I) (he : b i ≠ j) :
    withinBin b j (i.val + 1) = withinBin b j i.val := by
  ext x
  by_cases hx : x = i
  · simp [withinBin, hx, he]
  · have := mt Fin.ext hx
    simp [withinBin]
    omega

theorem weight_next (j : Bin I) (i : Item I) (he : b i = j) :
    weight b j (i.val+1) = weight b j i.val + I.a i := by
  unfold weight
  rw [within_next b j i he, Finset.sum_insert (by simp [withinBin]), Nat.add_comm]

theorem passed_next (j : Bin I) (i : Item I) (he : b i = j) :
    passed b j (i.val+1) = insert i (passed b j i.val) := by
  unfold passed
  rw [within_next b j i he, Finset.union_insert]

theorem weight_full (hp : Packing I b) (j : Bin I) : weight b j (3 * I.m) = I.B := by
  have he : withinBin b j (3 * I.m) = Finset.univ.filter (fun i => b i = j) := by
    ext i
    simp [withinBin]
  rw [weight, he, Finset.sum_filter]
  exact hp j

theorem passed_full (j : Bin I) : passed b j (3 * I.m) = earlier b (j.val+1) := by
  ext i
  simp [passed, earlier, withinBin, Fin.ext_iff]
  omega

def binPrefix (h : Valid3P I) (hp : Packing I b) (j : Bin I) :
    (n : ℕ) → n ≤ 3 * I.m →
    Path (node (position j 0 0) (closed (earlier b j.val)))
      (node (position j (weight b j n) 0) (closed (passed b j n)))
  | 0, _ =>
      (Path.nil (good_closed h (earlier b j.val) (position_lt h j 0 0 (by omega)))).cast
        rfl (by simp [weight, passed, withinBin])
  | n+1, hn =>
    let i : Item I := ⟨n, hn⟩
    let u := binPrefix h hp j n (by omega)
    if he : b i = j then
      have hi : i ∉ passed b j i.val := by simp [passed, earlier, withinBin, he]
      have hs : weight b j i.val + I.a i ≤ I.B := by
        rw [← weight_next b j i he]
        exact weight_le b hp j _
      (u.append (readItem h _ j hi hs)).cast rfl (by
        rw [weight_next b j i he, passed_next b j i he])
    else
      u.cast rfl (by unfold weight passed; rw [within_skip b j i he])

def readBin (h : Valid3P I) (hp : Packing I b) (j : Bin I) :
    Path (node (position j 0 0) (closed (earlier b j.val)))
      (node (position j I.B 0) (closed (earlier b (j.val+1)))) :=
  (binPrefix b h hp j _ le_rfl).cast rfl (by rw [weight_full b hp, passed_full])

end TTOrder.Encode
