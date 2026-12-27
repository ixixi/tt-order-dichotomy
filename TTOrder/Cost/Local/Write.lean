module

public import TTOrder.Cost.Local.Sound

/-! Write the rows and coordinates of a bounded chain into ordinary
lists. Column indices and local choices are tuples of length j. -/

@[expose] public section
namespace TTOrder.Local

open Oracle Height
variable {K : Type} [Field K] {j m p r h N : ℕ}

noncomputable def table {X Y : Type} [Fintype X] (k : X → Y) (f : X → K) :
    List (Y × K) := Finset.univ.toList.map (fun x => (k x, f x))

theorem fetch_table {X Y : Type} [Fintype X] [DecidableEq Y] {k : X → Y}
    (hk : Function.Injective k) (f : X → K) (x : X) :
    fetch (table k f) (k x) = f x := by
  classical
  rw [fetch,table,List.filter_map]
  have he : (fun a : X => decide (k a = k x)) =
      (fun a => decide (a = x)) := by
    funext a
    simp [hk.eq_iff]
  simp only [Function.comp_def,he]
  have hl : (Finset.univ.toList : List X).filter (fun a => decide (a = x)) = [x] := by
    apply List.perm_singleton.mp
    rw [List.perm_ext_iff_of_nodup ((Finset.nodup_toList _).filter _) (by simp)]
    intro y
    simp
  simp only [hl,List.map_cons,List.map_nil,List.getD_cons_zero]

omit [Field K] in
theorem table_length {X Y : Type} [Fintype X] (k : X → Y) (f : X → K) :
    (table k f).length = Fintype.card X := by simp [table]

omit [Field K] in
theorem mem_table {X Y : Type} [Fintype X] {k : X → Y} {f : X → K} {a : Y × K}
    (ha : a ∈ table k f) : ∃ x, (k x,f x) = a := by
  obtain ⟨x,_,e⟩ := List.mem_map.mp ha
  exact ⟨x,e⟩

def rowKey (a : Fin r × LiftIndex j p) : RKey j := (a.1.val,a.2.1,key a.2.2)
def mixKey (a : (Fin j → Fin m) × Fin h × Fin r) : CKey := (key a.1,a.2.1.val,a.2.2.val)

theorem row_inj : Function.Injective (rowKey (r := r) (j := j) (p := p)) := by
  rintro ⟨a,s,x⟩ ⟨b,t,y⟩ he
  simp only [rowKey,Prod.mk.injEq,Fin.val_inj,key_injective.eq_iff] at he ⊢
  exact he

theorem mix_inj : Function.Injective (mixKey (h := h) (r := r) (j := j) (m := m)) := by
  rintro ⟨z,a,i⟩ ⟨v,b,k⟩ he
  simp only [mixKey,Prod.mk.injEq,Fin.val_inj,key_injective.eq_iff] at he ⊢
  exact he

noncomputable def store (A : Frame K j p) (l : List (CKey × K)) : Raw K j :=
  (A.r,table rowKey (fun a : Fin A.r × LiftIndex j p => A.row a.1 a.2),l)

theorem read_store (A : Frame K j p) (l : List (CKey × K)) :
    readFrame p (store A l) = A := by
  have he : (fun (a : Fin A.r) (x : LiftIndex j p) => row (store A l) a.val x.1 (key x.2)) =
      A.row := by
    funext a x
    exact fetch_table row_inj (fun v : Fin A.r × LiftIndex j p => A.row v.1 v.2) (a,x)
  exact congrArg (Frame.mk A.r) he

theorem key_digits (v : Fin j → Fin m) (hm : m ≤ N) : Digits j N (key v) := by
  refine ⟨List.length_ofFn,fun x hx => ?_⟩
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hx
  exact (v i).isLt.le.trans hm

omit [Field K] in
theorem store_limits {P : K → Prop} (A : Frame K j p) (hA : Bounded P A)
    (hp : p ≤ N) (l : List (CKey × K))
    (hl : l.length ≤ N^j*maxRank j N*maxRank j N)
    (hs : ∀ a ∈ l, Digits j N a.1.1 ∧ a.1.2.1 ≤ maxRank j N ∧ a.1.2.2 ≤ maxRank j N ∧ P a.2) :
    Limits P N (store A l) := by
  have hw : j.factorial * p^j ≤ maxRank j N := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hp j)
  have hr := hA.1.trans hw
  refine ⟨hr,?_,hl,?_,hs⟩
  · simp only [store,table_length,Fintype.card_prod,Fintype.card_fin,Fintype.card_perm,Fintype.card_fun]
    exact Nat.mul_le_mul hr hw
  · intro a ha
    obtain ⟨⟨i,s,x⟩,rfl⟩ := mem_table ha
    exact ⟨i.isLt.le.trans hr,key_digits x hp,hA.2 i (s,x)⟩

omit [Field K] in
theorem mix_limits {P : K → Prop} (hm : m ≤ N) (hh : h ≤ maxRank j N) (hr : r ≤ maxRank j N)
    (c : (Fin j → Fin m) → Fin h → Fin r → K) (hc : ∀ z a i, P (c z a i)) :
    let l := table mixKey (fun v : (Fin j → Fin m) × Fin h × Fin r => c v.1 v.2.1 v.2.2)
    l.length ≤ N^j*maxRank j N*maxRank j N ∧
    ∀ a ∈ l, Digits j N a.1.1 ∧ a.1.2.1 ≤ maxRank j N ∧ a.1.2.2 ≤ maxRank j N ∧ P a.2 := by
  refine ⟨?_,fun a ha => ?_⟩
  · simp only [table_length,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,← mul_assoc]
    exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_le_pow_left hm j) hh) hr
  · obtain ⟨⟨z,b,i⟩,rfl⟩ := mem_table ha
    exact ⟨key_digits z hm,b.isLt.le.trans hh,i.isLt.le.trans hr,hc z b i⟩

end TTOrder.Local
