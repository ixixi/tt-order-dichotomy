module

public import TTOrder.Cost.Prepare.Row

/-! The large-family branch also needs a pivot. The nonzero sweep
label gives its two tuples of coordinates and its common outside
covector. The arithmetic stays in the input field, even if the rank
queries were interpreted after extension of scalars. -/

@[expose] public section
namespace TTOrder.Prepare
open Finset Oracle

structure Data (K : Type) {I : Type} (n : I → ℕ) (L R : Finset I) (j : ℕ) where
  a : Fin j → Cells n L
  b : Fin j → Cells n R
  base : Covectors K n

variable {I K F : Type} [Fintype I] [DecidableEq I] [Field K] [Field F]
  {n : I → ℕ} {w : List I} {j k : ℕ}
  {L R J H S : Finset I} {T : Tensor K n}

def Data.Valid (d : Data K n L R j) (T : Tensor K n) (hd : Disjoint L R) : Prop :=
  ((contracted T L R hd d.base).submatrix d.a d.b).det ≠ 0

def Data.pivot (d : Data K n L R j) (T : Tensor K n) (hd : Disjoint L R)
    (h : d.Valid T hd) : Product.Pivot T L R j := ⟨hd,d.base,d.a,d.b,h⟩

def Data.map (φ : K →+* F) (d : Data K n L R j) : Data F n L R j :=
  ⟨d.a,d.b,fun i x => φ (d.base i x)⟩

theorem Data.Valid.map {d : Data K n L R j} {hd : Disjoint L R}
    (h : d.Valid T hd) (φ : K →+* F) :
    (d.map φ).Valid (fun x => φ (T x)) hd := by
  rw [Data.Valid,Data.map]
  dsimp only
  rw [contracted_map]
  change (φ.mapMatrix ((contracted T L R hd d.base).submatrix d.a d.b)).det ≠ 0
  rw [← φ.map_det,map_ne_zero_iff φ φ.injective]
  exact h

variable [DecidableEq K] (z : Coord n)

def decode (w : List I) (L R : Finset I) (t : Fin j) (u : Plan K n j) :
    Data K n L R j :=
  let x := Recover.materialize z w u
  let base := Recover.store w (fun _ _ => 0)
    (fun i => Recover.store (List.finRange (n i)) 0 (u i t t))
  ⟨x.rows L,x.rows R,base⟩

theorem decode_table (hw : w.toFinset = univ) (t : Fin j) (P : Product.Pivot T L R j) :
    (decode z w L R t (table P.a P.b P.base)).Valid T P.disj := by
  let d := decode z w L R t (table P.a P.b P.base)
  have him (i : I) : i ∈ w := List.mem_toFinset.mp (by rw [hw]; exact mem_univ _)
  have ha : d.a = P.a := by
    funext a i
    change Fin j at a
    dsimp only [d,decode,Recover.materialize,Recover.Frame.rows]
    rw [Recover.store_mem _ _ _ a (List.mem_finRange a),
      Recover.store_mem _ _ _ i.val (him i.val)]
    have he : table P.a P.b P.base i.val a a = fun v => if v = P.a a i then 1 else 0 := by
      funext v
      simp [table,weight,i.property]
    rw [he,Recover.read_delta]
  have hb : d.b = P.b := by
    funext a i
    change Fin j at a
    dsimp only [d,decode,Recover.materialize,Recover.Frame.rows]
    rw [Recover.store_mem _ _ _ a (List.mem_finRange a),
      Recover.store_mem _ _ _ i.val (him i.val)]
    have he : table P.a P.b P.base i.val a a = fun v => if v = P.b a i then 1 else 0 := by
      funext v
      simp [table,weight,i.property,disjoint_right.mp P.disj i.property]
    rw [he,Recover.read_delta]
  have hc : P.A d.base = P.A P.base := by
    apply P.congr_A
    intro i hi hj
    funext v
    dsimp only [d,decode]
    rw [Recover.store_mem _ _ _ i (him i),Recover.store_mem _ _ _ v (List.mem_finRange v)]
    simp [table,weight,hi,hj]
  change ((P.A d.base).submatrix d.a d.b).det ≠ 0
  rw [ha,hb,hc]
  exact P.det

def pivot (C : Train K n w 1) (l : List K) (L R : Finset I) (j : ℕ) :
    Option (Data K n L R j) × ℕ :=
  if h : 0 < j then
    let r := SweepWork.test L R l j C
    (r.1.map fun x => decode z w L R ⟨0,h⟩ x.2,
     r.2 + (j*(j+1)+j)*(w.map n).sum)
  else (none,0)

theorem pivot_some (C : Train K n w 1) (l : List K) (hn : w.Nodup)
    (ha : w.toFinset = univ) (hd : Disjoint L R)
    {d : Data K n L R j} (h : (pivot z C l L R j).1 = some d) :
    d.Valid C.eval hd := by
  rw [pivot] at h
  split at h
  next hj =>
    obtain ⟨x,hx,rfl⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨P,_,ht,_⟩ := SweepWork.extract L R l C hn ha hd hx
    rw [ht]
    exact decode_table z ha _ P
  contradiction

theorem pivot_ready (C : Train K n w 1) (l : List K) (φ : K →+* F)
    (hn : w.Nodup) (ha : w.toFinset = univ) (hs : 5 < l.toFinset.card)
    [Infinite F] {p : Pending I}
    (ht : (fun x => φ (C.eval x)) ≠ 0)
    (h : Ready (fun x => φ (C.eval x)) J H S k p) :
    let L := p.outer S
    ∃ d, (pivot z C l L Sᶜ p.size).1 = some d ∧
      ∃ hd : Disjoint L Sᶜ, d.Valid C.eval hd ∧
        (d.map φ).Valid (fun x => φ (C.eval x)) hd := by
  intro L
  have hd : Disjoint L Sᶜ := disjoint_compl_right.mono_left sdiff_subset
  have hj : 0 < p.size := (cutRank_pos ht S).trans_eq h.size.symm
  have he := SweepWork.decision L Sᶜ l φ C hn ha hd
    (show p.size < l.toFinset.card from h.pivot_size.2.trans_lt (by omega))
  have hu : (pivot z C l L Sᶜ p.size).1 ≠ none := by
    rw [pivot,dite_eq_left hj]
    dsimp only
    exact fun ht => he.mp h.pivot_size.1.ge (Option.map_eq_none_iff.mp ht)
  obtain ⟨d,hd'⟩ := Option.ne_none_iff_exists'.mp hu
  have hv := pivot_some z C l hn ha hd hd'
  exact ⟨d,hd',hd,hv,hv.map φ⟩

def pivotOps (d D W g : ℕ) := capOps d D W g 5 + 24*(d*D)

private theorem one_test (d D W g : ℕ) (hj : 0 < j) (t : ℕ) (h : j ≤ t) :
    SweepWork.totalOps j d D W g ≤ capOps d D W g t := by
  induction t with
  | zero => omega
  | succ t ih =>
    rw [capOps]
    rcases h.eq_or_lt with rfl|h
    · exact Nat.le_add_right _ _
    · exact (ih (by omega)).trans (Nat.le_add_left _ _)

omit [Fintype I] in
theorem pivot_cost (C : Train K n w 1) (l : List K) (L R : Finset I)
    {D W : ℕ} (hw : ∀ t ≤ w.length, C.bond t ≤ W) (hd : ∀ i ∈ w, n i ≤ D)
    (hs : 5 < l.toFinset.card) (hj : j ≤ 4) :
    (pivot z C l L R j).2 ≤ pivotOps w.length D W l.length := by
  have hl : (w.map n).sum ≤ w.length*D := by
    have h := List.sum_le_length_nsmul (w.map n) D (by
      intro x hx
      obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hx
      exact hd _ hi)
    simpa only [List.length_map,smul_eq_mul] using h
  rw [pivot]
  split
  next hj' =>
    have hq : j*(j+1)+j ≤ 24 := Nat.add_le_add
      (Nat.mul_le_mul hj (Nat.add_le_add_right hj 1)) hj
    exact Nat.add_le_add
      ((SweepWork.test_cost L R l C (show j < l.toFinset.card by omega) hw hd).trans
        (one_test _ _ _ _ hj' _ (by omega))) (Nat.mul_le_mul hq hl)
  exact Nat.zero_le _

end TTOrder.Prepare
