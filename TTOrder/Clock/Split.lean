module

public import TTOrder.Clock.Markers
public import TTOrder.Cuts

/-! A triangular minor for a split guard. The other guard has at most
one bit on the row side, after transposing the cut when necessary. -/

@[expose] public section
namespace TTOrder.Clock

variable {I : Instance} {K : Type} [Field K] {S : Finset (Axis I)} {s : Bool}

/-- The specified endpoint has at most one bit in S. -/
def Few (S : Finset (Axis I)) (s : Bool) : Prop :=
  ∃ k : Fin 3, ∀ i, Sum.inr (s, i) ∈ S → i = k

theorem few_or_compl (S : Finset (Axis I)) (s : Bool) : Few S s ∨ Few Sᶜ s := by
  have ha (i j k : Fin 3) (h : ∀ n, n = i ∨ n = j ∨ n = k)
      (he : Sum.inr (s, i) ∈ S ↔ Sum.inr (s, j) ∈ S) : Few S s ∨ Few Sᶜ s := by
    by_cases hi : Sum.inr (s, i) ∈ S
    · right
      refine ⟨k, fun n hn => ?_⟩
      have hm := Finset.mem_compl.mp hn
      rcases h n with rfl | rfl | rfl
      · exact (hm hi).elim
      · exact (hm (he.mp hi)).elim
      · rfl
    · left
      refine ⟨k, fun n hn => ?_⟩
      rcases h n with rfl | rfl | rfl
      · exact (hi hn).elim
      · exact (hi (he.mpr hn)).elim
      · rfl
  by_cases h : Sum.inr (s, 0) ∈ S ↔ Sum.inr (s, 1) ∈ S
  · exact ha 0 1 2 (by decide) h
  by_cases h' : Sum.inr (s, 0) ∈ S ↔ Sum.inr (s, 2) ∈ S
  · exact ha 0 2 1 (by decide) h'
  exact ha 1 2 0 (by decide) (by tauto)

theorem endpoint_partner (h : Valid3P I) (s : Bool) :
    ∃ (e : Edge I 0) (b : Bool) (w : Ordinary I),
      edgeEnd (e, b) = .inr s ∧ edgeEnd (e, !b) = .inl w := by
  obtain ⟨⟨e, b⟩, he⟩ := (matched_endpoint_iff h 0 s).mpr rfl
  cases hw : edgeEnd (e, !b) with
  | inl w => exact ⟨e, b, w, he, hw⟩
  | inr u =>
    have hp := congrArg vertexPos he
    have hq := congrArg vertexPos hw
    have hm := clockSteps_ge h
    simp only [edgeEnd, stepEnd, vertexPos_at] at hp hq
    cases s <;> cases u <;> cases b <;> simp [vertexPos] at hp hq <;> omega

theorem label_of_ordinary (h : Valid3P I) {c : Color} {x y : Bits I}
    (hx : Sector c x) (hy : Sector c y)
    (ho : ∀ w : Ordinary I, x (.inl w) = y (.inl w)) (s : Bool) :
    endpointLabel x s = endpointLabel y s := by
  have hx' := guardLabel_color_bit (endpointLabel x s)
  have hy' := guardLabel_color_bit (endpointLabel y s)
  rw [hx.1] at hx'
  rw [hy.1] at hy'
  rw [← hx', ← hy']
  by_cases hz : c = 0
  · subst c
    obtain ⟨e, b, w, he, hw⟩ := endpoint_partner h s
    have h0 : Numbered 0 := by unfold Numbered; decide
    have hx'' := h0.equal hx e b
    have hy'' := h0.equal hy e b
    rw [he, hw] at hx'' hy''
    exact congrArg (guardLabel 0) (hx''.trans ((ho w).trans hy''.symm))
  · simp [guardLabel, hz]

private def index (i : Fin 6) : Fin 3 := ⟨i.val / 2, by omega⟩
private def tag (i : Fin 6) : Bit := ⟨i.val % 2, by omega⟩

private theorem bit_of_label {x y : Bits I} (hs : endpointLabel x s = endpointLabel y s)
    (i : Fin 3) (hi : x (.inr (s, i)) = y (.inr (s, i))) :
    x (.inr (s, 0)) = y (.inr (s, 0)) := by
  apply guardRep_injective (endpointLabel x s) i
  change guardRep (endpointLabel x s) (readGuard x s 0) i =
    guardRep (endpointLabel x s) (readGuard y s 0) i
  unfold endpointLabel at hs ⊢
  rw [congrFun (guardRep_code (readGuard x s)) i, hs,
    congrFun (guardRep_code (readGuard y s)) i]
  exact hi

/-- Read the main diagonal in color order, with the two complementary
representatives of the split endpoint consecutive within each sector. -/
theorem split_minor (K : Type) [Field K] (h : Valid3P I)
    (hs : SplitGuard S s) (hf : Few S (!s))
    {v : Ordinary I} (hv : Safe S v) :
    ∃ x : Fin 6 → Bits I, (∀ i, gadget K I (x i) = 1) ∧
      ∀ i j : Fin 6, j.val / 2 ≤ i.val / 2 → j ≠ i → gadget K I (mix S (x i) (x j)) = 0 := by
  obtain ⟨k, hk⟩ := hf
  obtain ⟨color, word, hgood, hex⟩ := markers hv
  have hrep : ∀ (q : Label) (k : Fin 3), ∃ b : Bit, guardRep q b k = 0 := by decide
  choose first hfirst using fun i => hrep (guardLabel (color i) (word i (.inr (!s)))) k
  let u := fun (i : Fin 6) (b : Bool) => if b = s then tag i else first (index i)
  let x := fun i => decorate (color (index i)) (word (index i)) (u i)
  have hx (i : Fin 6) : Sector (color (index i)) (x i) := (hgood _).sector h _
  have hk0 (i : Fin 6) : x i (.inr (!s, k)) = 0 := by
    change guardRep (guardLabel _ _) (u i (!s)) k = 0
    rw [show u i (!s) = first (index i) from ite_eq_right (Bool.not_eq_self s).mp]
    exact hfirst _
  have htag (i : Fin 6) : x i (.inr (s, 0)) = tag i := by
    change u i s = tag i
    exact ite_eq_left rfl
  refine ⟨x, fun i => ite_eq_left ⟨_, hx i⟩, ?_⟩
  intro i j hblock hji
  unfold gadget
  rw [ite_eq_right]
  rintro ⟨d, hd⟩
  let y := mix S (x i) (x j)
  have hl : endpointLabel y (!s) = endpointLabel (x j) (!s) := by
    apply congrArg guardCode
    funext a
    change (if Sum.inr (!s, a) ∈ S then x i (.inr (!s, a)) else x j (.inr (!s, a))) = _
    split
    · rename_i ha
      rw [hk a ha, hk0]
      exact (hk0 j).symm
    · rfl
  have hc : d = color (index j) := (hd.1 (!s)).symm.trans
    ((congrArg guardColor hl).trans ((hx j).1 (!s)))
  subst d
  have hle : index j ≤ index i := hblock
  rcases hle.eq_or_lt with he | ht
  · have ho (w : Ordinary I) : y (.inl w) = x j (.inl w) := by
      change (if Sum.inl w ∈ S then word (index i) (.inl w) else word (index j) (.inl w)) = _
      rw [← he, ite_self]
      rfl
    have hi : Sector (color (index j)) (x i) := he.symm ▸ hx i
    have heq : endpointLabel y s = endpointLabel (x j) s :=
      label_of_ordinary h hd (hx j) ho s
    have heq' : endpointLabel y s = endpointLabel (x i) s := by
      apply label_of_ordinary h hd hi
      intro w
      change y (.inl w) = x i (.inl w)
      rw [ho]
      change word (index j) (.inl w) = word (index i) (.inl w)
      rw [he]
    obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := hs
    have hb1 := bit_of_label heq' a (ite_eq_left ha)
    have hb2 := bit_of_label heq b (ite_eq_right hb)
    have ht := hb1.symm.trans hb2
    rw [htag, htag] at ht
    have he' := congrArg Fin.val he
    have ht' := congrArg Fin.val ht
    simp only [index, tag] at he' ht'
    omega
  · exact hex _ _ ht _ (fun w hw => ite_eq_left hw) hd

/-- The three diagonal blocks are two-by-two identities. -/
theorem split_unit_minor (K : Type) [Field K] (h : Valid3P I)
    (hs : SplitGuard S s) (hf : Few S (!s)) {v : Ordinary I} (hv : Safe S v) :
    ∃ (l : Fin 6 → Cells (fun _ : Axis I => 2) S)
      (r : Fin 6 → ((a : {a // a ∉ S}) → Fin 2)),
      let M := (flatten (gadget K I) S).submatrix l r
      M.det = 1 ∧ (∀ i j : Fin 6, j.val / 2 ≤ i.val / 2 → M i j = if i = j then 1 else 0) := by
  obtain ⟨x, hx, hzero⟩ := split_minor K h hs hf hv
  let l := fun (i : Fin 6) (a : {a // a ∈ S}) => x i a.val
  let r := fun (i : Fin 6) (a : {a // a ∉ S}) => x i a.val
  let M := (flatten (gadget K I) S).submatrix l r
  have hd (i : Fin 6) : M i i = 1 := by
    change gadget K I (mix S (x i) (x i)) = 1
    rw [mix_self, hx]
  have hu : M.IsUpperTriangular := fun i j hj => hzero i j (by change j < i at hj; omega) hj.ne
  refine ⟨l,r,?_,?_⟩
  · change M.det = 1
    rw [Matrix.det_of_isUpperTriangular hu]
    simp [hd]
  · intro i j hj
    by_cases he : i = j
    · subst j; exact (hd i).trans (ite_eq_left rfl).symm
    exact (hzero i j hj (Ne.symm he)).trans (ite_eq_right he).symm

theorem split_rank_few (K : Type) [Field K] (h : Valid3P I)
    (hs : SplitGuard S s) (hf : Few S (!s)) (hn : 7 ≤ (ordinaryAt S).card) :
    6 ≤ cutRank (gadget K I) S := by
  by_contra hsmall
  obtain ⟨v, hv⟩ := exists_safe h (S := S) (K := K) (by omega) hn
  obtain ⟨l, r, hd, _⟩ := split_unit_minor K h hs hf hv
  have hr := (flatten (gadget K I) S).rank_submatrix_le l r
  rw [Matrix.rank_of_det_ne_zero (hd.trans_ne one_ne_zero), Fintype.card_fin] at hr
  exact hsmall hr

end TTOrder.Clock

namespace TTOrder

variable {I : Instance} {K : Type} [Field K] {S : Finset (Axis I)} {s : Bool}

theorem SplitGuard.compl (hs : SplitGuard S s) : SplitGuard Sᶜ s := by
  obtain ⟨⟨i, hi⟩, ⟨j, hj⟩⟩ := hs
  exact ⟨⟨j, Finset.mem_compl.mpr hj⟩, i, fun h => Finset.mem_compl.mp h hi⟩

/-- A split endpoint costs at least six whenever both sides have seven
ordinary vertices. If the other endpoint is wholly on the column side,
only the row side needs seven. -/
theorem rank_split_guard_ge_six (K : Type) [Field K] (h : Valid3P I) :
    SplitGuardBound K I := by
  intro S s hs hn ho
  rcases ho with ht | ht
  · rcases Clock.few_or_compl S (!s) with hf | hf
    · exact Clock.split_rank_few K h hs hf hn
    · rw [← cutRank_compl]
      exact Clock.split_rank_few K h hs.compl hf ht
  · exact Clock.split_rank_few K h hs ⟨0, fun i hi => (ht i hi).elim⟩ hn

/-- All central times have the same orientation, including the two
boundary times with exactly seven ordinary vertices on one side. -/
theorem central_orientation (h : Valid3P I) {w : List (Axis I)} (hw : Fits (gadget K I) 5 w) :
    ∃ s, ∀ t ≤ w.length, CentralCut (cutAt ∅ w t) → Oriented (cutAt ∅ w t) s :=
  central_orientation_of_split_bound (rank_split_guard_ge_six K h) hw

theorem orient_start (h : Valid3P I) {w : List (Axis I)} (hw : Fits (gadget K I) 5 w) :
    ∃ u, (u = w ∨ u = w.reverse) ∧ Fits (gadget K I) 5 u ∧
      ∀ t ≤ u.length, CentralCut (cutAt ∅ u t) → Oriented (cutAt ∅ u t) false :=
  orient_start_of_split_bound (rank_split_guard_ge_six K h) hw

end TTOrder
