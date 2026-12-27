module

public import TTOrder.Cost.FlatPivot.Trace
public import TTOrder.Cost.Prepare.Pivot

/-! Interpret a row label directly in Prepare.Data. Positions on the
left and right are read from the same tuple, indexed by the row and
column respectively. Outside entries sum the weights of repeated
positions. -/

@[expose] public section
namespace TTOrder.FlatPivot

open Local RawBasis Partial Oracle Encoding
variable {K : Type} [Field K] {d j N : ℕ} {n : Fin d → ℕ}
  {P : K → Prop} {S : Finset K} {keep : Pool K → Pool K}
  {L R : Finset (Fin d)}

structure Represents (u : Raw K) (D : Prepare.Data K n L R j) : Prop where
  length : u.length = d
  left : ∀ (a : Fin j) (i : ↥L), pos u i.val.val a.val = (D.a a i).val
  right : ∀ (b : Fin j) (i : ↥R), pos u i.val.val b.val = (D.b b i).val
  base : ∀ (i : Fin d) (k : Fin (n i)), weight j u i.val k.val = D.base i k

omit [Field K] in
theorem get_label (z : Fin d → Partial.Symbol K) (i : Fin d) :
    ((List.finRange d).map z).getD i.val default = z i := by
  simp [List.getD_eq_getElem?_getD]

theorem from_label (C : Train K n (List.finRange d) 1) (hd : Disjoint L R)
    (z : Fin d → Partial.Symbol K) (hz : ∀ i, z i ∈ choices S j (n i))
    (hne : readout K j (bundle C (plan n j L R z)) ≠ 0) :
    ∃ D : Prepare.Data K n L R j, Represents ((List.finRange d).map z) D ∧ D.Valid C.eval hd := by
  choose x y he using fun i => (choice_iff (z i)).mp (hz i)
  let u := (List.finRange d).map z
  let w : Covectors K n := fun i k => weight j u i.val k.val
  let D : Prepare.Data K n L R j := ⟨fun a i => x i.val a,fun b i => x i.val b,w⟩
  have hp (i : Fin d) (a : Fin j) : pos u i.val a.val = (x i a).val := by
    rw [pos,get_label,he]
    exact digit (x i) a
  refine ⟨D,⟨by simp,fun a i => hp _ a,fun b i => hp _ b,fun _ _ => rfl⟩,?_⟩
  have ht : plan n j L R z = table D.a D.b D.base := by
    funext i a b k
    by_cases hl : i ∈ L
    · simp [plan,spec,probe,flags,hl,Oracle.table,TTOrder.weight,D,he i,key,Fin.val_inj]
    by_cases hr : i ∈ R
    · simp [plan,spec,probe,flags,hl,hr,Oracle.table,TTOrder.weight,D,he i,key,Fin.val_inj]
    · simp [plan,spec,flags,hl,hr,Oracle.table,TTOrder.weight,D,w,weight,u,probe]
  rw [ht,table_det C (List.nodup_finRange _) (List.toFinset_finRange _) hd] at hne
  exact hne

variable [DecidableEq K]

theorem witness_spec (C : Train K n (List.finRange d) 1) (l r : List ℕ)
    (hd : Disjoint (side d l) (side d r)) (hm : ∀ i, 0 < n i) (hc : j < S.card)
    (hs : FitsSize P S j (side d l) (side d r) C)
    (hw : ∀ t ≤ (List.finRange d).length, C.bond t ≤ N)
    (hl : d ≤ N) (hn : ∀ i, n i ≤ N) (hg : Guard P S j N keep)
    (hk : j ≤ partialRank C.eval (side d l) (side d r)) :
    ∃ D : Prepare.Data K n (side d l) (side d r) j,
      Represents (witness S j keep (Flat.data C) l r) D ∧ D.Valid C.eval hd := by
  let A := travel S j keep (path (side d l) (side d r) C)
  have ht := tracks _ _ C (List.nodup_finRange _) hm hs hw (List.length_finRange.trans_le hl) hn hg
  have ha := captures _ _ C (List.nodup_finRange _) hm hs hw (guard := id) (fun _ _ _ _ => rfl)
  rw [← ht.rows] at ha
  have ex : ∃ a ∈ A, signSum j a.1 ≠ 0 := by
    by_contra! hall
    obtain ⟨u,hu,he⟩ := (sweep_nonzero _ C (List.nodup_finRange _)).mp
      ((sweep_threshold C (List.nodup_finRange _) (List.toFinset_finRange _) hd hc).mp hk)
    apply he
    apply ha.detects _ _ u hu
    intro v hv
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hv
    rw [← score]
    exact hall _ ha
  let B := A.filter fun a => !(decide (signSum j a.1 = 0))
  have hb : B ≠ [] := by
    obtain ⟨a,ha,hx⟩ := ex
    exact List.ne_nil_of_mem (show a ∈ B by simp [B,ha,hx])
  obtain ⟨a,tail,hB⟩ := List.exists_cons_of_ne_nil hb
  have hm : a ∈ B := by rw [hB]; exact List.mem_cons_self
  obtain ⟨hm,he⟩ := List.mem_filter.mp hm
  obtain ⟨z,_,_,hz,hx,hz'⟩ := ht.trace a hm
  have hu : witness S j keep (Flat.data C) l r = (List.finRange d).map z := by
    rw [witness,layers_eq]
    change (B.map Prod.snd).getD 0 [] = _
    rw [hB]
    exact hz
  rw [hu]
  apply from_label C hd z (fun i => hz' i (List.mem_finRange i))
  rw [← hx,← score]
  simpa using he

end TTOrder.FlatPivot
