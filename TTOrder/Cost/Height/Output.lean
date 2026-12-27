module

public import TTOrder.Cost.ClockBits.Size
public import TTOrder.Cost.Encoding.Order

/-! Charge the dimension words and all physical values to the original
file, in any new axis order. This avoids multiplying a bound for the
largest dimension by the number of axes. -/

@[expose] public section
namespace TTOrder.Height

open Encoding
variable {I K : Type} {w : List I} {n : I → ℕ} {b M : ℕ}

theorem dim_total (w : List I) (n : I → ℕ) :
    (w.map n).sum = ∑ i : Fin w.length, n w[i] := by
  have e := List.map_ofFn (f := w.get) (g := n)
  rw [List.ofFn_get] at e
  rw [e,List.sum_ofFn]
  rfl

theorem dim_le_slots (C : Train K n w 1) (hp : ∀ t ≤ w.length, 0 < C.bond t) :
    (w.map n).sum ≤ (coefficients C).length := by
  rw [dim_total,slot_count]
  apply Finset.sum_le_sum
  intro i _
  exact (Nat.le_mul_of_pos_right _ (hp i i.isLt.le)).trans (Nat.le_mul_of_pos_right _ (hp _ i.isLt))

theorem output_slots (C : Train K n w 1) (hb : C.Bounded b) :
    (coefficients C).length ≤ (w.map n).sum * b * b := by
  rw [dim_total,slot_count,Finset.sum_mul,Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i _
  exact Nat.mul_le_mul (Nat.mul_le_mul_left _ (hb i i.isLt.le).2) (hb _ i.isLt).2

theorem bond_words (C : Train K n w 1) (hb : C.Bounded b) :
    ((rights C).dropLast.flatMap natCode).length ≤ w.length * (2*b+3) := by
  refine le_trans (flatMap_length_le ?_) (Nat.mul_le_mul_right _ ?_)
  · intro a ha
    obtain ⟨j,hj,he⟩ := List.mem_iff_getElem.mp (List.mem_of_mem_dropLast ha)
    have hj' : j < w.length := by rwa [rights_length] at hj
    have eq := rights_get C hj'
    rw [List.getElem?_eq_getElem hj,he,Option.some.injEq] at eq
    rw [eq]
    have := (hb (j+1) hj').2
    exact (natCode_length_le _).trans (by omega)
  rw [List.length_dropLast,rights_length]
  omega

/-- Size of a serialized train in the specified order. -/
def outputBits (N b M : ℕ) := N + N*(2*b+3) + N*b*b*M

variable {X : Input K} {s : Bits} {c : Code K}

theorem encode_output (r : Reader c) (h : Input.decode r s = some X)
    {v : List (Fin X.d)} (hv : v.Perm (List.finRange X.d))
    (C : Train K X.n v 1) (hb : C.Bounded b)
    (hc : ∀ x ∈ coefficients C, (c.put x).length ≤ M) :
    (encode c C).length ≤ outputBits s.length b M := by
  obtain ⟨hd,_,_,hw,_⟩ := Input.read_bounds r h
  have hvd : v.length ≤ s.length := by rw [hv.length_eq,List.length_finRange]; exact hd
  have hdims : (v.map X.n).sum ≤ s.length := by
    rw [(hv.map X.n).sum_eq]
    refine (dim_le_slots X.train (fun i hi => (hw i hi).1)).trans ?_
    rw [(Input.decode_iff r).mp h]
    exact entries_le_bits c _
  have hdw : ((v.map X.n).flatMap natCode).length =
      (((List.finRange X.d).map X.n).flatMap natCode).length :=
    ((hv.map X.n).flatMap (fun _ _ => List.Perm.refl _)).length_eq
  have hhead : (natCode v.length).length + ((v.map X.n).flatMap natCode).length ≤ s.length := by
    rw [hv.length_eq,hdw,(Input.decode_iff r).mp h,Input.write,encode,header]
    simp only [List.length_append]
    omega
  have hl := (output_slots C hb).trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hdims))
  rw [encode,header,List.length_append,List.length_append,List.length_append]
  exact Nat.add_le_add (Nat.add_le_add hhead
    ((bond_words C hb).trans (Nat.mul_le_mul_right _ hvd)))
    ((flatMap_length_le hc).trans (Nat.mul_le_mul_right _ hl))

variable [Field K]

theorem order_perm {v : List (Fin X.d)} (hf : Fits X.eval b v) :
    v.Perm (List.finRange X.d) := by
  apply (List.perm_ext_iff_of_nodup hf.1 (List.nodup_finRange _)).mpr
  intro a
  rw [← List.mem_toFinset,hf.2.1,← List.mem_toFinset,List.toFinset_finRange]

theorem order_ne_nil {v : List (Fin X.d)} (hf : Fits X.eval b v) : v ≠ [] := by
  refine List.ne_nil_iff_length_pos.mpr ?_
  rw [(order_perm hf).length_eq,List.length_finRange]
  exact X.nonempty

/-- Short output includes the original tensor after the decoder names
the axes by position. The bound charges the TT, not a separate list
of names identifying its axes with the original order. -/
def Short (r : Reader c) (X : Input K) (v : List (Fin X.d)) (b B : ℕ) :=
  ∃ C : Train K X.n v 1, C.eval = X.eval ∧ C.Bounded b ∧
    (∀ t ≤ v.length, C.bond t = max 1 (cutRank X.eval (v.take t).toFinset)) ∧
    (encode c C).length ≤ B ∧
    ∃ Y : Input K, ∃ f : Fin Y.d ≃ Fin X.d, ∃ he : ∀ j, Y.n j = X.n (f j),
      (List.finRange Y.d).map f = v ∧ Input.decode r (encode c C) = some Y ∧
      (∀ t, Y.train.bond t = C.bond t) ∧
      ∀ x : Coord X.n, Y.eval (reindex f he x) = X.eval x

theorem short_of_sizes (r : Reader c) (h : Input.decode r s = some X)
    {v : List (Fin X.d)} (hf : Fits X.eval b v)
    (C : Train K X.n v 1) (he : C.eval = X.eval) (hb : C.Bounded b)
    (ht : ∀ t ≤ v.length, C.bond t = max 1 (cutRank X.eval (v.take t).toFinset))
    (hc : ∀ x ∈ coefficients C, (c.put x).length ≤ M) :
    Short r X v b (outputBits s.length b M) := by
  refine ⟨C,he,hb,ht,encode_output r h (order_perm hf) C hb hc,?_⟩
  obtain ⟨Y,f,hf',hw,hy,hb',he'⟩ := decode_order r C (order_ne_nil hf) hf.1 hf.2.1
    X.positive (fun t ht => (hb t ht).1)
  exact ⟨Y,f,hf',hw,hy,hb',fun x => (he' x).trans (congrFun he x)⟩

/-- Every valid order over a fixed finite field admits a linear-size
serialization with minimal positive internal bonds. -/
theorem finite_output [DecidableEq K] (l : List K) (hl : ∀ x, x ∈ l)
    (h : Input.decode (fixedReader l hl) s = some X) (hb : 1 ≤ b)
    {v : List (Fin X.d)} (hf : Fits X.eval b v) :
    Short (fixedReader l hl) X v b (outputBits s.length b l.length) := by
  have hw := order_ne_nil hf
  have hs (C : Train K X.n v 1) :
      ∀ x ∈ coefficients C, ((fixed l hl).put x).length ≤ l.length :=
    fun x _ => (fixed_length l hl x).le
  by_cases hz : X.eval = 0
  · refine short_of_sizes _ h hf (Train.zeros v) ((Train.zeros_eval hw).trans hz.symm)
      ?_ ?_ (hs _)
    · intro t _
      rw [Train.zeros_bond]
      exact ⟨Nat.zero_lt_one,hb⟩
    intro t _
    rw [Train.zeros_bond,hz,cutRank_zero,max_eq_left (Nat.zero_le _)]
  obtain ⟨C,he,hr⟩ := exact_bonds hz hf.1 hw hf.2.1
  refine short_of_sizes _ h hf C he ?_ ?_ (hs C)
  · intro t ht
    rw [hr _ ht]
    exact ⟨cutRank_pos hz _,by simpa [cutAt] using ((walk_univ_iff X.eval hb).mpr hf).2.2.2 t ht⟩
  intro t ht
  rw [hr _ ht,max_eq_right (cutRank_pos hz _)]

end TTOrder.Height
