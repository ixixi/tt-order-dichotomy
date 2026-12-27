module

public import TTOrder.Cost.Fixed.Order

/-! The checker accepts exactly the orders of the tensor on a letter tape. -/

@[expose] public section
namespace TTOrder.Fixed

variable {D W : ℕ}

theorem valid_iff (d : ℕ) (p : List ℕ) :
    valid d p = true ↔ p.Perm (List.range d) := by
  simp only [valid,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true]
  constructor
  · rintro ⟨hl,ha⟩
    exact ((List.nodup_range.subperm (fun i h => ha i h)).perm_of_length_le
      (by simp [hl])).symm
  · intro hp
    exact ⟨by simpa using hp.length_eq,fun _ h => hp.mem_iff.mpr h⟩

theorem valid_decode (d : ℕ) (hd : 0 < d) (p : List ℕ) (h : valid d p = true) :
    ∃ w : List (Fin d), w.Nodup ∧ w.toFinset = Finset.univ ∧ w.map Fin.val = p := by
  have hp := (valid_iff d p).mp h
  let f : ℕ → Fin d := fun i => if h : i < d then ⟨i,h⟩ else ⟨0,hd⟩
  have eq : (p.map f).map Fin.val = p := by
    rw [List.map_map]
    refine (List.map_congr_left (g := id) ?_).trans (List.map_id _)
    intro i hi
    simp [f,List.mem_range.mp (hp.mem_iff.mp hi)]
  refine ⟨p.map f, List.Nodup.of_map Fin.val (by rw [eq]; exact hp.nodup_iff.mpr List.nodup_range), ?_, eq⟩
  ext i
  simp only [List.mem_toFinset,Finset.mem_univ,iff_true,List.mem_map]
  exact ⟨i.val,hp.mem_iff.mpr (List.mem_range.mpr i.isLt),by simp [f]⟩

theorem valid_encode {d : ℕ} (w : List (Fin d)) (hn : w.Nodup)
    (hu : w.toFinset = Finset.univ) : valid d (w.map Fin.val) = true := by
  have hl := List.toFinset_card_of_nodup hn
  rw [hu,Finset.card_univ,Fintype.card_fin] at hl
  simp only [valid,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,List.length_map]
  refine ⟨hl.symm,fun i hi => List.mem_map.mpr ⟨⟨i,List.mem_range.mp hi⟩,?_,rfl⟩⟩
  rw [← List.mem_toFinset,hu]
  exact Finset.mem_univ _

theorem range_pos (d : ℕ) :
    (List.finRange d).map Fin.val = List.range d := by
  apply List.ext_getElem <;> simp

theorem mark_flags (u : List (Letter D W)) (w : List (Fin u.length)) :
    mark u (w.map Fin.val) = flags w.toFinset (tag u) := by
  rw [mark,← range_pos,flags,tag,List.ofFn_eq_map,List.map_map,List.map_map]
  apply List.map_congr_left
  intro i _
  have h : i.val ∈ w.map Fin.val ↔ i ∈ w := by
    simp [List.mem_map,Fin.val_inj]
  simp [Function.comp,h,List.getD_eq_getElem?_getD]

variable (K : Type) [Field K] [NeZero W] (b : ℕ)

theorem check_prefixes (hb : 1 ≤ b) (u : List (Letter D W))
    (w : List (Fin u.length)) (hn : w.Nodup) (hu : w.toFinset = Finset.univ) :
    ((List.range (u.length+1)).all fun t =>
      !(test K (b+1) (mark u ((w.map Fin.val).take t)))) = true ↔
      Fits (checkTensor K u) b w := by
  have hl := List.toFinset_card_of_nodup hn
  rw [hu,Finset.card_univ,Fintype.card_fin] at hl
  rw [← walk_univ_iff _ hb]
  simp only [List.all_eq_true,List.mem_range,Nat.lt_succ_iff,Bool.not_eq_true',
    ← List.map_take,mark_flags,test_false_iff,Walk,cutAt]
  simp [hl,hn,hu]

theorem eligible_iff (hb : 1 ≤ b) (u : List (Letter D W)) (p : List ℕ) :
    eligible K b u p = true ↔ 14 < u.length ∧
      b+1 ≤ cutRank (checkTensor K u) ((List.finRange u.length).take 14).toFinset ∧
      ∃ w, Fits (checkTensor K u) b w ∧ w.map Fin.val = p := by
  simp only [eligible,Bool.and_eq_true,decide_eq_true_eq]
  have key (h : 14 < u.length) :
      test K (b+1) (mark u (List.range 14)) = true ↔
      b+1 ≤ cutRank (checkTensor K u) ((List.finRange u.length).take 14).toFinset := by
    have e : ((List.finRange u.length).take 14).map Fin.val = List.range 14 := by
      rw [List.map_take,range_pos,List.take_range,min_eq_left h.le]
    rw [← e,mark_flags,flags,test_iff]
  constructor
  · rintro ⟨⟨⟨hl,hr⟩,hv⟩,ha⟩
    obtain ⟨w,hn,hu,rfl⟩ := valid_decode u.length (by omega) p hv
    exact ⟨hl,(key hl).mp hr,w,(check_prefixes K b hb u w hn hu).mp ha,rfl⟩
  · rintro ⟨hl,hr,w,hw,rfl⟩
    exact ⟨⟨⟨hl,(key hl).mpr hr⟩,valid_encode w hw.1 hw.2.1⟩,
      (check_prefixes K b hb u w hw.1 hw.2.1).mpr hw⟩

theorem eligible_exists (hb : 1 ≤ b) (u : List (Letter D W)) :
    (∃ p, eligible K b u p = true) ↔ 14 < u.length ∧
      b+1 ≤ cutRank (checkTensor K u) ((List.finRange u.length).take 14).toFinset ∧
      HasOrder (checkTensor K u) b := by
  simp only [eligible_iff K b hb,HasOrder]
  constructor
  · rintro ⟨p,h,r,w,f,_⟩
    exact ⟨h,r,w,f⟩
  · rintro ⟨h,r,w,f⟩
    exact ⟨_,h,r,w,f,rfl⟩

end TTOrder.Fixed
