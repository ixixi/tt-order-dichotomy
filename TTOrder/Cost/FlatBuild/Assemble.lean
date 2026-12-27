module

public import TTOrder.Cost.FlatBuild.Stream
public import TTOrder.Cost.FlatBuild.Layer

/-! Correctness along the output order. A chosen row at a cut becomes
an input index of the very next core. The rows at different cuts need
not form nested sets of coordinates. -/

@[expose] public section
namespace TTOrder.FlatBuild

open Encoding Recover RawBasis Finset
variable {K : Type} [Field K] {b p : ℕ} {X : Input K} {eval : Value K} {f : Finder}

def dims (X : Input K) := (List.finRange X.d).map X.n

omit [Field K] in
theorem dim_read (i : Fin X.d) : (dims X).getD i.val 0 = X.n i := by
  simp [dims,List.getD_eq_getElem?_getD]

omit [Field K] in
theorem side_next (l : Path) (i : Fin X.d) :
    side X.d (l ++ [i.val]) = insert i (side X.d l) := by
  ext a
  simp [side,Fin.val_inj,or_comm]

theorem empty_stream (eval : Value K) (f : Finder) (b : ℕ)
    (l : Path) (v : List (Fin X.d)) :
    stream eval f b (dims X) true l (v.map Fin.val) =
      Flat.data (Train.zeros (K := K) (n := X.n) v) := by
  induction v generalizing l with
  | nil => rfl
  | cons i v ih =>
    simp only [List.map_cons,stream,blockAt,ite_true,dim_read,Train.zeros,Flat.data,ih]
    congr 1
    exact make_eq _ _ (fun _ _ _ => rfl)

theorem assemble (he : Accurate X.eval eval) (hf : Finds X.eval b f) (nz : X.eval ≠ 0)
    (l : Path) (v : List (Fin X.d)) (hv : v ≠ [])
    (hw : Walk (cutRank X.eval) b (side X.d l) univ v)
    (A : Fin p → Cells X.n (side X.d l)) (ha : Before (left f l) A) :
    ∃ U : Train K X.n v p, stream eval f b (dims X) false l (v.map Fin.val) = Flat.data U ∧
      (∀ x t, U.run x t 0 = X.eval (fill (side X.d l) (A t) x)) ∧
      ∀ t, 0 < t → t ≤ v.length → U.bond t = cutRank X.eval (cutAt (side X.d l) v t) := by
  induction v generalizing l p with
  | nil => contradiction
  | cons i v ih =>
    have hd : (dims X).length = X.d := by simp [dims]
    by_cases h : v = []
    · subst v
      have hu : insert i (side X.d l) = univ := by simpa [cutAt] using hw.last
      refine ⟨.cons (Recover.last X.train (origin X) i A) .nil,?_,?_,?_⟩
      · simp only [List.map_cons,List.map_nil,stream,blockAt,decide_true,Bool.false_eq_true,
          ite_true,ite_false,dim_read,hd,ha.1,Flat.data]
        congr 1
        apply make_eq
        intro x t k
        rw [Subsingleton.elim k 0,last_eq]
        exact component_last he b l ha i x t 0 (origin X) (fun _ => rfl)
      · intro x t
        rw [Train.run,Train.run,Matrix.mul_one,last_eq,← fill_addCell i (A t) x]
        apply congrArg X.eval
        funext j
        have hj : j ∈ insert i (side X.d l) := hu.symm ▸ mem_univ _
        simp [fill,hj]
      · intro t ht hl
        have ht1 : t = 1 := by simp at hl; omega
        subst t
        change 1 = _
        rw [show cutAt (side X.d l) [i] 1 = univ from hw.last]
        exact Nat.le_antisymm (cutRank_pos nz _) (cutRank_univ_le_one _)
    · have hw' : Walk (cutRank X.eval) b (side X.d (l ++ [i.val])) univ v := by
        rw [side_next]
        simpa using (walk_split (u := [i]) (v := v) hw).2
      obtain ⟨F,hF,hr,hdet⟩ := FlatBuild.materialize hf (l ++ [i.val])
      have hle : cutRank X.eval (side X.d (l ++ [i.val])) ≤ b := by
        simpa [cutAt] using hw'.2.2.2 0 (Nat.zero_le _)
      have hb := hr.trans_le (min_le_right _ _)
      rw [min_eq_left hle] at hr
      have hnext : Before (left f (l ++ [i.val])) (F.rows (side X.d (l ++ [i.val]))) := by
        simpa [left] using forwards hF (side X.d (l ++ [i.val]))
      obtain ⟨U,hu,hx,hbond⟩ := ih _ h hw' _ hnext
      rw [side_next] at hr hdet hx hbond
      refine ⟨.cons (Recover.layer X.train i A F) U,?_,?_,?_⟩
      · have hv' : v.map Fin.val ≠ [] := by simpa using h
        simp only [List.map_cons,stream,blockAt,decide_eq_false hv',Bool.false_eq_true,
          ite_false,dim_read,hd,ha.1,hF.1,hu,Flat.data]
        congr 1
        apply make_eq
        intro x t k
        rw [layer_eq]
        exact component_layer he hF hb l ha i x t k
      · intro x t
        rw [Train.run,Matrix.mul_apply]
        simp only [layer_eq,hx]
        exact (expansion hdet hr (addCell i (A t) (x i)) x).trans
          (congrArg X.eval (fill_addCell i (A t) x))
      · rintro (_ | t) ht hlen
        · omega
        have eq : cutAt (side X.d l) (i :: v) (t+1) = cutAt (insert i (side X.d l)) v t := by
          simp [cutAt,insert_union,union_insert]
        rw [eq,Train.bond]
        cases t with
        | zero => simpa only [Train.bond,cutAt,List.take_zero,List.toFinset_nil,union_empty] using hr
        | succ t => exact hbond _ (Nat.succ_pos _) (Nat.succ_le_succ_iff.mp hlen)

end TTOrder.FlatBuild
