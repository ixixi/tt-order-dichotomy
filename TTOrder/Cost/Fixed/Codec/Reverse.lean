module

public import TTOrder.Cost.Fixed.Codec.Decode

/-! Reverse direction. Read each deterministic row as the unique
outgoing state when it exists. Missing transitions stay undefined.
The two boundary layers use only state zero on their external side. -/

@[expose] public section
namespace TTOrder.Fixed

variable {K I : Type} [Field K] {D W p q : ℕ} [NeZero W] {w : List I}

namespace Codec

omit [NeZero W] in
theorem layer_of_rows (r : Fin p → Fin W) (s : Fin q → Fin W)
    (hr : Function.Injective r) (hs : Function.Injective s) (G : Encoding.Core K D p q)
    (hd : ∀ x i, Train.PartialRow (G x i)) :
    ∃ f : Letter D W, G = layer K r s f := by
  classical
  have find (x : Fin D) (i : Fin p) :
      ∃ z : Option (Fin W), ∀ j, G x i j = if z = some (s j) then 1 else 0 := by
    by_cases h : ∃ j, G x i j = 1
    · obtain ⟨k,hk⟩ := h
      refine ⟨some (s k),fun j => ?_⟩
      split
      next e => exact (hs (Option.some.inj e)) ▸ hk
      next e =>
        exact ((hd x i).1 j).resolve_right (fun hj => e (congrArg (some ∘ s) ((hd x i).2 _ _ hk hj)))
    exact ⟨none,fun j => ((hd x i).1 j).resolve_right (fun hj => h ⟨_,hj⟩)⟩
  choose y hy using find
  refine ⟨fun x => Function.extend r (y x) (fun _ => none),?_⟩
  funext x
  ext i j
  simp only [layer,Matrix.of_apply,hr.extend_apply]
  exact hy x i j

theorem tail_words (c : Encoding.Code K) (C : Train K (fun _ : I => D) w W)
    (hw : w ≠ []) (hd : C.Deterministic)
    (hb : ∀ j, j < w.length → C.bond j = W) :
    ∃ (v : List (Letter D W)) (g : Letter D W), v.length + 1 = w.length ∧
      (Encoding.coefficients C).flatMap c.put = v.flatMap (bodyBits c) ++ lastBits c g := by
  induction w with
  | nil => contradiction
  | cons i w ih =>
    cases C with
    | @cons _ _ _ q G C =>
      obtain ⟨hg,hc⟩ := hd
      cases w with
      | nil =>
        cases C with
        | nil =>
          obtain ⟨g,rfl⟩ := layer_of_rows (W := W) id (fun _ => 0)
            Function.injective_id (fun _ _ _ => Subsingleton.elim ..) G hg
          refine ⟨[],g,rfl,?_⟩
          simp [Encoding.coefficients,lastBits,last]
      | cons a w =>
        have hq : q = W := by simpa only [Train.bond] using hb 1 (by simp)
        subst q
        obtain ⟨f,rfl⟩ := layer_of_rows id id Function.injective_id Function.injective_id G hg
        obtain ⟨v,g,hv,e⟩ := ih C (List.cons_ne_nil _ _) hc
          (fun j hj => hb (j+1) (Nat.succ_lt_succ hj))
        refine ⟨f :: v,g,by simp only [List.length_cons]; exact congrArg Nat.succ hv,?_⟩
        rw [Encoding.coefficients,List.flatMap_append,e,List.flatMap_cons,List.append_assoc]
        rfl

theorem from_train (c : Encoding.Code K) (C : Train K (fun _ : I => D) w 1)
    (hw : 2 ≤ w.length) (hd : C.Deterministic)
    (hb : ∀ j, 0 < j → j < w.length → C.bond j = W) :
    ∃ u : List (Letter D W), u.length = w.length ∧ pack c u = Encoding.encode c C := by
  rw [Encoding.encode,header C hb]
  cases C with
  | nil => simp at hw
  | @cons i w _ q G C =>
    have hq : q = W := by simpa only [Train.bond] using hb 1 Nat.one_pos hw
    subst q
    obtain ⟨hg,hc⟩ := hd
    obtain ⟨f,rfl⟩ := layer_of_rows (W := W) (fun _ => 0) id
      (fun _ _ _ => Subsingleton.elim ..) Function.injective_id G hg
    obtain ⟨v,g,hv,e⟩ := tail_words c C (by rintro rfl; simp at hw) hc
      (fun j hj => hb (j+1) (Nat.succ_pos _) (Nat.succ_lt_succ hj))
    refine ⟨f :: (v ++ [g]),by simp [hv],?_⟩
    rw [pack_split,Encoding.coefficients,List.flatMap_append,e,List.length_cons,← hv]
    simp only [firstBits,first,List.append_assoc]

end Codec

theorem pack_write (c : Encoding.Code K) (X : Encoding.Input K)
    (hlen : 2 ≤ X.d) (hdim : ∀ i, X.n i = D) (hdet : X.train.Deterministic)
    (hbond : ∀ j, X.train.bond j = if 0 < j ∧ j < X.d then W else 1) :
    ∃ u : List (Letter D W), u.length = X.d ∧ pack c u = Encoding.Input.write c X := by
  obtain ⟨d,n,C,hd,hp,hb⟩ := X
  dsimp only [Encoding.Input.write] at *
  have he : n = fun _ => D := funext hdim
  subst n
  obtain ⟨u,hu,hw⟩ := Codec.from_train c C (W := W)
    (by simpa only [List.length_finRange] using hlen) hdet (by
      intro j hj h
      rw [List.length_finRange] at h
      exact (hbond j).trans (ite_eq_left ⟨hj,h⟩))
  exact ⟨u,hu.trans List.length_finRange,hw⟩

end TTOrder.Fixed
