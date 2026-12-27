module

public import TTOrder.Cost.Recover.Core

/-! Build the train from left to right in the requested order. A
nonzero tensor needs no padding. The zero tensor has all bonds one.
The computation takes the order and does not inspect a proof of success. -/

@[expose] public section
namespace TTOrder.Recover
open Finset Encoding

variable {I K : Type} [DecidableEq I] [Fintype I] [Field K] [DecidableEq K]
  {n : I → ℕ} {w v : List I} {p b : ℕ} {J : Finset I}
  (z : Coord n) (C : Train K n w 1)

def build (b : ℕ) : {p : ℕ} → {J : Finset I} → (Fin p → Cells n J) →
    (v : List I) → v ≠ [] → Train K n v p × ℕ
  | _,_,_,[],h => (h rfl).elim
  | p,J,a,i::v,_ =>
    if h : v = [] then
      h.symm ▸ (Train.cons (last C z i a) .nil,n i*p*pointCharge C)
    else
      let f := search z C (insert i J) b
      let U := build b (f.1.rows (insert i J)) v h
      (Train.cons (layer C i a f.1) U.1,
       (f.2 + layerOps (n i) p f.1.r (pointCharge C)) + U.2)

def recover (b : ℕ) (v : List I) (hv : v ≠ []) : Train K n v 1 × ℕ :=
  let t := SweepWork.test (∅ : Finset I) (∅ : Finset I)ᶜ [] 1 C
  if t.1.isSome then
    let u := build z C b (J := ∅) (p := 1)
      (fun _ i => (notMem_empty _ i.property).elim) v hv
    (u.1,t.2+u.2)
  else (Train.zeros v,t.2)

omit [Fintype I] [DecidableEq I] [DecidableEq K] [Field K] in
theorem listed {m q : ℕ} {P : K → Prop} (G : Core K m p q)
    (h : ∀ v t k, P (G v t k)) (x : K) (hx : x ∈ entries G) : P x := by
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hx
  exact h _ _ _

theorem build_spec (hn : w.Nodup) (hw : w.toFinset = univ) (nz : C.eval ≠ 0)
    (a : Fin p → Cells n J) (hv : v ≠ []) (h : Walk (cutRank C.eval) b J univ v)
    {P : K → Prop} (he : ∀ x, P (C.eval x))
    (hc : ∀ (S : Finset I) (F : Frame n), F.r ≤ b → (F.matrix S C.eval).det ≠ 0 →
      ∀ l k, P (coords F S C.eval l k)) :
    let U := (build z C b a v hv).1
    (∀ x t, U.run x t 0 = C.eval (fill J (a t) x)) ∧
    (∀ t, 0 < t → t ≤ v.length → U.bond t = cutRank C.eval (cutAt J v t)) ∧
    ∀ x ∈ coefficients U, P x := by
  induction v generalizing J p with
  | nil => contradiction
  | cons i v ih =>
    by_cases hv' : v = []
    · subst v
      have hu : insert i J = univ := by simpa [cutAt] using h.last
      simp only [build,dite_eq_left rfl]
      refine ⟨?_,?_,?_⟩
      · intro x t
        rw [Train.run,Train.run,Matrix.mul_one,last_eq,← fill_addCell i (a t) x]
        congr 1
        funext k
        have hk : k ∈ insert i J := hu.symm ▸ mem_univ k
        simp only [fill,dite_eq_left hk]
      · intro t ht hlen
        have ht1 : t = 1 := by simp at hlen; omega
        subst t
        have hu' : cutAt J [i] 1 = univ := h.last
        rw [hu']
        exact le_antisymm (cutRank_pos nz _) (cutRank_univ_le_one C.eval)
      rw [coefficients,coefficients,List.append_nil]
      apply listed
      intro x t k
      rw [Subsingleton.elim k 0,last_eq]
      exact he _
    have hh : Walk (cutRank C.eval) b (insert i J) univ v := by
      simpa using (walk_split (u := [i]) (v := v) h).2
    let F := (search z C (insert i J) b).1
    have hr : cutRank C.eval (insert i J) ≤ b := by
      simpa [cutAt] using hh.2.2.2 0 (Nat.zero_le _)
    have hs := search_spec z C (insert i J) hn hw b
    have hf : F.r = cutRank C.eval (insert i J) := hs.1.trans (min_eq_left hr)
    obtain ⟨ht,hb,hp⟩ := ih (F.rows (insert i J)) hv' hh
    simp only [build,dite_eq_right hv']
    refine ⟨?_,?_,?_⟩
    · intro x t
      rw [Train.run,Matrix.mul_apply]
      unfold F at ht
      simp only [layer_eq,ht]
      exact (expansion hs.2 hf (addCell i (a t) (x i)) x).trans
        (congrArg C.eval (fill_addCell i (a t) x))
    · rintro (_ | t) ht' hlen
      · omega
      have eq : cutAt J (i :: v) (t+1) = cutAt (insert i J) v t := by
        simp [cutAt,insert_union,union_insert]
      rw [eq,Train.bond]
      cases t with
      | zero => simpa only [Train.bond,cutAt,List.take_zero,List.toFinset_nil,union_empty] using hf
      | succ t => exact hb _ (Nat.succ_pos _) (Nat.succ_le_succ_iff.mp hlen)
    intro x hx
    rw [coefficients,List.mem_append] at hx
    rcases hx with hx|hx
    · refine listed _ ?_ x hx
      intro s t k
      rw [layer_eq]
      exact hc _ _ (hf.trans_le hr) hs.2 _ _
    exact hp _ hx

end TTOrder.Recover
