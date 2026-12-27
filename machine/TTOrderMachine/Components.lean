module

public import TTOrderMachine.Partial
public import TTOrderMachine.Transducer
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat

/-! Compile a solver on one component to a search on the whole input.
Each component is listed in axis order and occurs exactly once, indexed
by its smallest member. No factor tensors need to be serialized. -/

@[expose] public section
namespace TTOrder.Grouping

open Encoding RawBasis Cslib.Encoding Turing.MultiTapeTM ComputableInPolyTime

variable {K L : Type} [Field K] [Field L] {c : Code K} {r : Reader c}
  {φ : K →+* L} {e : K ↪ Encoding.Bits} {b d : ℕ}
  {X : Type} {a : X ↪ Encoding.Bits} {n : Fin d → ℕ}

def axes (C : Finset (Fin d)) := (List.range d).filter fun j => decide (j ∈ C.image Fin.val)

theorem mem_axes {C : Finset (Fin d)} (i : Fin d) : i.val ∈ axes C ↔ i ∈ C := by
  simp [axes,i.isLt,Fin.val_injective.eq_iff]

theorem side_axes (C : Finset (Fin d)) : side d (axes C) = C := by
  ext i
  simp [side,mem_axes]

def same (p : Partial.Probe r φ) (s : Encoding.Bits) (i j : ℕ) :=
  decide (i = j) || !p.lower 2 (s,[i],[j])

def group (p : Partial.Probe r φ) (s : Encoding.Bits) (m i : ℕ) :=
  (List.range m).filter (same p s i)

theorem group_time (p : Partial.Probe r φ) {s : X → Encoding.Bits} {m i : X → ℕ}
    (hs : ComputableInPolyTime s a encBits) (hm : ComputableInPolyTime m a encUnary)
    (hi : ComputableInPolyTime i a encUnary) :
    ComputableInPolyTime (fun x => group p (s x) (m x) (i x)) a (encList encUnary) := by
  have h := fst a encUnary
  have hu := hi.comp h
  have hv := snd a encUnary
  have hl := (cons encUnary).comp (hu.prod (const []))
  have ht := (cons encUnary).comp (hv.prod (const []))
  have hq := (p.time 2).comp ((hs.comp h).prod (hl.prod ht))
  exact filterWithInput (test := fun x => same p (s x) (i x)) (range.comp hm)
    (bool_or' (decide_eq' hu hv) (bool_not.comp hq))

theorem side_one (i : Fin d) : side d [i.val] = {i} := by
  ext j
  simp [side,Fin.val_injective.eq_iff]

theorem group_eq (p : Partial.Probe r φ) {s : Encoding.Bits} {u : Input K}
    (hu : Input.decode r s = some u) (i : Fin u.d) :
    group p s u.d i.val = axes (component (fun x => φ (u.eval x)) i) := by
  apply List.filter_congr
  intro j hj
  let t : Fin u.d := ⟨j,List.mem_range.mp hj⟩
  change same p s i.val t.val = decide (t.val ∈ _)
  rw [Bool.eq_iff_iff,decide_eq_true_eq,same,Bool.or_eq_true,decide_eq_true_eq,
    Fin.val_injective.eq_iff]
  simp only [Finset.mem_image,Fin.val_injective.eq_iff,exists_eq_right,mem_component]
  by_cases he : i = t
  · exact iff_of_true (.inl he) (.inl he)
  have hd : Disjoint (side u.d [i.val]) (side u.d [t.val]) := by simp [side_one,he]
  have h := p.correct 2 (by decide) hu _ _ hd
  rw [side_one,side_one] at h
  simp [SameComponent,he,← not_lt,← h]


def leaders (p : Partial.Probe r φ) (s : Encoding.Bits) (m : ℕ) :=
  (List.range m).filter fun i => (group p s m i).all fun j => decide (i ≤ j)

def partition (p : Partial.Probe r φ) (s : Encoding.Bits) (m : ℕ) :=
  (leaders p s m).map (group p s m)

theorem partition_time (p : Partial.Probe r φ) {s : X → Encoding.Bits} {m : X → ℕ}
    (hs : ComputableInPolyTime s a encBits) (hm : ComputableInPolyTime m a encUnary) :
    ComputableInPolyTime (fun x => partition p (s x) (m x)) a (encList (encList encUnary)) := by
  have hu := fst a encUnary
  have hg := group_time p (hs.comp hu) (hm.comp hu) (snd a encUnary)
  have ht := allWithInput (test := fun x j => decide (x.2 ≤ j)) hg
    (unary_le' (snd' (fst' id')) (snd' id'))
  have hl := filterWithInput (test := fun x i =>
    (group p (s x) (m x) i).all fun j => decide (i ≤ j)) (range.comp hm) ht
  exact mapWithInput (f := fun x => group p (s x) (m x)) hl hg

noncomputable def least (T : Tensor L n) (i : Fin d) :=
  (axes (component T i)).all fun j => decide (i.val ≤ j)

noncomputable def parts (T : Tensor L n) :=
  ((List.finRange d).filter (least T)).map (component T)

theorem partition_eq (p : Partial.Probe r φ) {s : Encoding.Bits} {u : Input K}
    (hu : Input.decode r s = some u) :
    partition p s u.d = (parts (fun x => φ (u.eval x))).map axes := by
  rw [partition,leaders,← Fixed.range_pos u.d,List.filter_map,List.map_map,parts,List.map_map]
  simp only [Function.comp_def,group_eq p hu]
  rfl

theorem least_iff (T : Tensor L n) (i : Fin d) :
    least T i = true ↔ ∀ j ∈ component T i, i ≤ j := by
  simp only [least,List.all_eq_true,decide_eq_true_eq]
  constructor
  · exact fun h j hj => h j.val ((mem_axes _).mpr hj)
  · intro h j hj
    obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp (of_decide_eq_true (List.mem_filter.mp hj).2)
    exact h k hk

variable [Infinite L]

theorem parts_spec (T : Tensor L n) : (parts T).Nodup ∧ (parts T).toFinset = components T := by
  unfold parts
  constructor
  · refine List.Nodup.map_on ?_ ((List.nodup_finRange d).filter _)
    intro i hi j hj he
    have hx := (least_iff T i).mp (List.mem_filter.mp hi).2
    have hy := (least_iff T j).mp (List.mem_filter.mp hj).2
    rw [← he] at hy
    exact le_antisymm (hx j (he ▸ mem_component.mpr (.inl rfl))) (hy i (mem_component.mpr (.inl rfl)))
  · ext C
    rw [List.mem_toFinset,List.mem_map]
    constructor
    · rintro ⟨i,_,rfl⟩
      exact component_mem _ _
    · intro hc
      let j := C.min' (component_nonempty hc)
      have hj : component T j = C := component_of_mem hc (Finset.min'_mem _ _)
      refine ⟨j,List.mem_filter.mpr ⟨List.mem_finRange _,(least_iff T j).mpr ?_⟩,hj⟩
      rw [hj]
      exact fun i hi => Finset.min'_le _ _ hi


def LocalSearch (r : Reader c) (φ : K →+* L) (b : ℕ) : Prop :=
  ∃ g : Encoding.Bits × List ℕ → List ℕ,
    ComputableInPolyTime g (encProd encBits (encList encUnary)) (encList encUnary) ∧
    ∀ {s : Encoding.Bits} {u : Input K}, Input.decode r s = some u →
      let T := fun x => φ (u.eval x)
      T ≠ 0 → ∀ C ∈ components T, Reach (cutRank T) b ∅ C →
        ∃ w, Walk (cutRank T) b ∅ C w ∧ w.map Fin.val = g (s,axes C)

omit [Infinite L] in
theorem zero_iff (p : Partial.Probe r φ) {s : Encoding.Bits} {u : Input K}
    (hu : Input.decode r s = some u) :
    p.lower 1 (s,[],[]) = true ↔ (fun x => φ (u.eval x)) = 0 := by
  have hs : side u.d [] = ∅ := by simp [side]
  rw [p.correct 1 (by decide) hu _ _ (by simp [hs]),hs]
  constructor
  · intro h
    by_contra he
    rw [partialRank_one_side he] at h
    exact Nat.lt_irrefl _ h
  · intro h
    rw [h]
    have hu := partialRank_sound (0 : Tensor L u.n) (Finset.empty_subset (∅ : Finset (Fin u.d)))
      (show Disjoint (∅ : Finset (Fin u.d)) ∅ by simp)
    exact Nat.lt_succ_of_le (hu.trans_eq (cutRank_zero _))

theorem expand {g : Finset (Fin d) → List ℕ} {T : Tensor L n} (ht : T ≠ 0)
    (hb : 1 ≤ b) (hg : ∀ C ∈ components T, ∃ w, Walk (cutRank T) b ∅ C w ∧ w.map Fin.val = g C) :
    ∃ w, w.map Fin.val = (parts T).flatMap g ∧ Fits T b w := by
  choose! u hu using hg
  obtain ⟨hd,hs⟩ := parts_spec T
  refine ⟨_,?_,components_concat ht hb u (fun C hc => (hu C hc).1) _ hd hs⟩
  rw [List.map_flatMap]
  exact List.flatMap_congr fun C hc => (hu C (hs ▸ List.mem_toFinset.mpr hc)).2

variable [DecidableEq K]

theorem searchable (p : Partial.Probe r φ) (T : RawBasis.Test r b e)
    (hb : 1 ≤ b) (h : LocalSearch r φ b) : FlatBuild.Searchable r b := by
  obtain ⟨g,hg,hg'⟩ := h
  let m := fun s => (Parsing.candidate T.letter s).length
  have hm : ComputableInPolyTime m encBits encUnary :=
    (length_list _).comp (Parsing.candidate_time T.fast)
  have ha := partition_time p id' hm
  have hu := flatMapWithInput (f := fun s C => g (s,C)) ha hg
  have hz := (p.time 1).comp ((id' (encIn := encBits)).prod (const ([],[])))
  refine ⟨_,ite' hz (range.comp hm) hu,?_⟩
  rintro s ⟨u,hs,hfit⟩
  have he : m s = u.d := by simp [m,(decoded T hs).2,Flat.length]
  let U := fun x => φ (u.eval x)
  have hw : HasOrder U b := (hasOrder_map _ _ _).mpr hfit
  refine ⟨u,hs,?_⟩
  change ∃ w, w.map Fin.val =
    (if p.lower 1 (s,[],[]) then List.range (m s)
     else (partition p s (m s)).flatMap fun C => g (s,C)) ∧ Fits u.eval b w
  rw [he,partition_eq p hs,List.flatMap_map]
  split
  · next hz =>
      refine ⟨_,Fixed.range_pos u.d,(fits_map φ _ _ _).mp ?_⟩
      rw [(zero_iff p hs).mp hz]
      exact ⟨List.nodup_finRange _,List.toFinset_finRange _,fun _ _ _ =>
        (cutRank_zero _).trans_le (Nat.zero_le _)⟩
  · next hz =>
      have hn : U ≠ 0 := mt (zero_iff p hs).mpr hz
      have hv := (hasOrder_iff_components hn hb).mp hw
      obtain ⟨w,he,hw⟩ := expand (g := fun C => g (s,axes C)) hn hb
        (fun C hc => hg' hs hn C hc (hv C hc))
      exact ⟨w,he,(fits_map φ _ _ _).mp hw⟩

end TTOrder.Grouping
