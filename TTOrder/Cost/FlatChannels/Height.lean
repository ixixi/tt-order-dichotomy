module

public import TTOrder.Cost.FlatChannels.Extract

/-! The sparse outside covectors have integer entries of bounded
height. One weighted contraction per channel shares the denominator
of the input suffix. -/

@[expose] public section
namespace TTOrder.FlatChannels

open RawBasis Encoding Height
variable {K : Type} [Field K] {j p d N : ℕ} {n : Fin d → ℕ} {w : List (Fin d)}
  {L R B : Finset (Fin d)} {z : FlatPivot.Raw ℚ} {P : ℚ → Prop}

def Bounded (j : ℕ) (z : FlatPivot.Raw ℚ) :=
  ∀ (i : ℕ) (a : Fin j), Cleared 1 j ((z.getD i default).2.getD a.val 0)

theorem bound_of_empty (j : ℕ) : Bounded j [] := by
  intro i a
  change Cleared 1 j ((([] : FlatPivot.Raw ℚ).getD i ([],[])).2.getD a.val 0)
  simpa using Cleared.zero 1 j

theorem bound_of_label (u : Fin d → Partial.Symbol ℚ)
    (h : ∀ i ∈ List.finRange d, u i ∈ Partial.choices (grid j) j (n i)) :
    Bounded j ((List.finRange d).map u) := by
  intro i a
  by_cases hi : i < d
  · change Cleared 1 j ((((List.finRange d).map u).getD (⟨i,hi⟩ : Fin d).val default).2.getD a.val 0)
    rw [FlatPivot.get_label]
    obtain ⟨x,y,he⟩ := (Partial.choice_iff _).mp (h ⟨i,hi⟩ (List.mem_finRange _))
    rw [he]
    simp only [Partial.letters,List.getD_eq_getElem?_getD,List.getElem?_ofFn,dite_eq_left a.isLt,
      Option.getD_some]
    cases y a with
    | none => exact Cleared.zero _ _
    | some t => exact on_grid t.property
  · have he : ((List.finRange d).map u).getD i default = ([],[]) := by
      rw [List.getD_eq_getElem?_getD,List.getElem?_eq_none (by simpa using Nat.le_of_not_lt hi)]
      rfl
    rw [he]
    simpa using Cleared.zero 1 j

theorem bound_witness {keep : FlatPivot.Pool ℚ → FlatPivot.Pool ℚ}
    (C : Train ℚ n (List.finRange d) 1) (l r : List ℕ) (hm : ∀ i, 0 < n i)
    (hs : Partial.FitsSize P (grid j) j (side d l) (side d r) C)
    (hw : ∀ t ≤ (List.finRange d).length, C.bond t ≤ N) (hl : d ≤ N) (hn : ∀ i, n i ≤ N)
    (hg : FlatPivot.Guard P (grid j) j N keep) :
    Bounded j (FlatPivot.witness (grid j) j keep (Flat.data C) l r) := by
  let A := FlatPivot.travel (grid j) j keep (Partial.path (side d l) (side d r) C)
  let B := A.filter fun a => !(decide (signSum j a.1 = 0))
  have ht := FlatPivot.tracks _ _ C (List.nodup_finRange _) hm hs hw (List.length_finRange.trans_le hl) hn hg
  rw [FlatPivot.witness,Partial.layers_eq]
  change Bounded j ((B.map Prod.snd).getD 0 [])
  cases he : B with
  | nil => exact bound_of_empty j
  | cons a l =>
    have ha : a ∈ B := by rw [he]; exact List.mem_cons_self
    obtain ⟨u,_,_,hu,_,hu'⟩ := ht.trace a (List.mem_filter.mp ha).1
    change Bounded j a.2
    rw [hu]
    exact bound_of_label u hu'

theorem bound_channel (hz : Bounded j z) (i : Fin d) (x : Fin (n i)) (a : Prepare.Channel j)
    (k : Fin (n i)) : Cleared 1 (j+j) (channels n j L R B z i x a k) := by
  rw [channels,probe]
  split
  · split; exact Cleared.one _; exact Cleared.zero _ _
  rw [Partial.probe]
  split
  · split; exact Cleared.one _; exact Cleared.zero _ _
  split
  · split; exact Cleared.one _; exact Cleared.zero _ _
  rw [Local.sum_range]
  apply Cleared.sum
  · intro t
    split
    · exact hz _ _
    exact Cleared.zero _ _
  rw [Fintype.card_fin]
  exact Nat.lt_two_pow_self.le

theorem rational_size (C : Train ℚ n w p) (hz : Bounded j z)
    (hc : payload (Encoding.coefficients C) ≤ N) (hd : w.length ≤ N) :
    FitsSize (Partial.Small (j+1) N) (channels n j L R B z) C := by
  induction C with
  | nil => exact True.intro
  | @cons i w p q G C ih =>
    rw [FitsSize]
    refine ⟨ih ?_ ((Nat.le_succ _).trans hd),?_⟩
    · rw [Encoding.coefficients,payload_append] at hc
      exact (Nat.le_add_left _ _).trans hc
    intro x y
    have hm : 2 * payload (Encoding.coefficients (Train.cons G C)) + (j+j)*(i::w).length ≤
        rowBits (j+1) N N := by
      unfold rowBits
      refine le_trans ?_ (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
      gcongr <;> omega
    apply ((Height.weighted (Train.cons G C)
      (fun i => channels n j L R B z i (x i) y.1)
      (fun _ _ k => bound_channel hz _ _ _ k) y.2).mono hm).word (denom_pos _)
    apply (denom_bound _).trans
    exact Nat.pow_le_pow_right (by decide) (hc.trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)))

theorem trivial_size (Z : Prepare.Channels K n j) (C : Train K n w p) :
    FitsSize (fun _ => True) Z C := by
  induction C with
  | nil => exact True.intro
  | cons G C ih => exact ⟨ih,fun _ _ => True.intro⟩

end TTOrder.FlatChannels
