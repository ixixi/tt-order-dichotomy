module

public import TTOrder.Cost.Auxiliary.Coordinates

/-! Each nonconstant core coefficient is either an endpoint coefficient
or a dot product on a single physical axis. The fused first core needs
no sum across channels because only one channel reaches a given state. -/

@[expose] public section
namespace TTOrder.Auxiliary.Batch

variable {I K : Type} [Field K] {n : I → ℕ} {m p q D : ℕ} {w : List I}
  (z : Weights K n m) (f : Fin m → Mat K)

inductive Source (z : Weights K n m) (f : Fin m → Mat K) (l : List K) (D : ℕ) : K → Prop
  | zero : Source z f l D 0
  | one : Source z f l D 1
  | endpoint (a : Fin m) (u v : Fin 3) : Source z f l D (f a u v)
  | dot (a : Fin m) (i : I) (h : n i ≤ D) (u : Fin (n i+1))
      (b : Fin (n i) → K) (hb : ∀ j, b j ∈ l) :
      Source z f l D (∑ j, z a i u j * b j)

theorem Source.grow {l l' : List K} {x : K} (h : Source z f l D x) (l₀ : List K)
    (he : l' = l₀ ++ l) : Source z f l' D x := by
  subst l'
  cases h with
  | zero => exact .zero
  | one => exact .one
  | endpoint => exact .endpoint _ _ _
  | dot a i h u b hb => exact .dot a i h u b (fun j => List.mem_append_right _ (hb j))

omit [Field K] in
theorem from_entries {n : ℕ} {G : Encoding.Core K n p q} {x : K}
    (hx : x ∈ Encoding.entries G) :
    ∃ (u : Fin n) (a : Fin p) (b : Fin q), x = G u a b := by
  obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hx
  exact ⟨_,_,_,rfl⟩

theorem dot_source {i : I} (G : Encoding.Core K (n i) p q)
    (l : List K) (hi : n i ≤ D) (u : Fin (n i + 1)) (a : Fin m) (r : Fin p) (s : Fin q) :
    Source z f (Encoding.entries G ++ l) D ((∑ j, z a i u j • G j) r s) := by
  simp only [Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul]
  exact .dot a i hi u (fun j => G j r s) (fun j =>
    List.mem_append_left _ (Encoding.entry_mem G j r s))

theorem tail_source (C : Train K n w p) (hd : ∀ i ∈ w, n i ≤ D) :
    ∀ x ∈ Encoding.coefficients (tail z f C), Source z f (Encoding.coefficients C) D x := by
  induction C with
  | nil =>
    intro x hx
    erw [tail,Encoding.coefficients,Encoding.coefficients,Encoding.coefficients] at hx
    rcases List.mem_append.mp hx with h|h
    · obtain ⟨u,a,b,rfl⟩ := from_entries h
      exact .endpoint _ _ _
    rw [List.append_nil] at h
    obtain ⟨u,a,b,rfl⟩ := from_entries h
    simp only [Matrix.of_apply]
    split
    · exact .one
    · exact .zero
  | @cons i v p q G C ih =>
    intro x hx
    erw [tail,Encoding.coefficients] at hx
    rcases List.mem_append.mp hx with h|h
    · obtain ⟨u,a,b,rfl⟩ := from_entries h
      simp only [layer,Matrix.of_apply]
      split
      · exact dot_source z f G _ (hd i List.mem_cons_self) _ _ _ _
      · exact .zero
    exact Source.grow z f (ih (fun i hi => hd i (List.mem_cons_of_mem _ hi)) x h) _ rfl

theorem first (i : I) (G : Encoding.Core K (n i) 1 q) (v : Fin (n i+1))
    (a : Fin m) (b : Fin q) (r : Fin 1) :
    ((Matrix.of (fun _ _ => 1) : Matrix (Fin 1) (Fin (m*1)) K) * layer z i G v)
      r (finProdFinEquiv (a,b)) = (∑ j, z a i v j • G j) 0 b := by
  rw [Matrix.mul_apply,← finProdFinEquiv.sum_comp,Fintype.sum_prod_type]
  simp only [layer,Matrix.of_apply,Equiv.symm_apply_apply,one_mul,
    Fintype.sum_unique,Fin.default_eq_zero]
  simp

theorem sources (C : Train K n w 1) (hw : w ≠ []) (hd : ∀ i ∈ w, n i ≤ D) :
    ∀ x ∈ Encoding.coefficients (build z f C), Source z f (Encoding.coefficients C) D x := by
  cases C with
  | nil => contradiction
  | @cons i v _ q G C =>
    intro x hx
    erw [build,tail,close,Encoding.coefficients] at hx
    rcases List.mem_append.mp hx with h|h
    · obtain ⟨u,r,s,rfl⟩ := from_entries h
      obtain ⟨⟨a,b⟩,rfl⟩ := finProdFinEquiv.surjective s
      erw [first]
      exact dot_source z f G _ (hd i List.mem_cons_self) _ _ _ _
    exact Source.grow z f (tail_source z f C
      (fun i hi => hd i (List.mem_cons_of_mem _ hi)) x h) _ rfl

/-- The number of summands for each coefficient is part of the
description. Starting the accumulator at zero uses one addition
and one multiplication per summand. -/
def Summands (z : Weights K n m) (f : Fin m → Mat K) (l : List K)
    (D : ℕ) (x : K) (r : ℕ) : Prop :=
  (r = 0 ∧ (x = 0 ∨ x = 1 ∨ ∃ a u v, x = f a u v)) ∨
  ∃ (a : Fin m) (i : I) (u : Fin (n i+1)) (b : Fin (n i) → K),
    (∀ j, b j ∈ l) ∧ r = n i ∧ n i ≤ D ∧ x = ∑ j, z a i u j * b j

theorem Source.num {l : List K} {x : K} (h : Source z f l D x) :
    ∃ r ≤ D, Summands z f l D x r := by
  cases h with
  | zero => exact ⟨0,Nat.zero_le _,.inl ⟨rfl,.inl rfl⟩⟩
  | one => exact ⟨0,Nat.zero_le _,.inl ⟨rfl,.inr (.inl rfl)⟩⟩
  | endpoint a u v => exact ⟨0,Nat.zero_le _,.inl ⟨rfl,.inr (.inr ⟨a,u,v,rfl⟩)⟩⟩
  | dot a i h u b hb => exact ⟨n i,h,.inr ⟨a,i,u,b,hb,rfl,h,rfl⟩⟩

theorem assembly (C : Train K n w 1) (hw : w ≠ []) (hm : 0 < m)
    (hd : ∀ i ∈ w, 0 < n i ∧ n i ≤ D) :
    let l := Encoding.coefficients C
    let out := Encoding.coefficients (build z f C)
    ∃ r : Fin out.length → ℕ, (∀ j, Summands z f l D out[j] (r j)) ∧
      ∑ j, 2 * r j ≤ (2 * m^2 * l.length + (9*m + 9)) * (2*D) := by
  intro l out
  have h (j : Fin out.length) := Source.num z f (sources z f C hw
    (fun i hi => (hd i hi).2) out[j] (List.getElem_mem _))
  choose r hr he using h
  refine ⟨r,he,?_⟩
  have hc := Finset.sum_le_card_nsmul Finset.univ (fun j => 2*r j) (2*D)
    (fun j _ => Nat.mul_le_mul_left _ (hr j))
  rw [Finset.card_univ,Fintype.card_fin,smul_eq_mul] at hc
  exact hc.trans (Nat.mul_le_mul_right _ (slots z f C hm (fun i hi => (hd i hi).1)))

end TTOrder.Auxiliary.Batch
