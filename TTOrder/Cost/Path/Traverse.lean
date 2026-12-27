module

public import TTOrder.Cost.Path.Scan
public import TTOrder.Cost.Path.Sectors
public import TTOrder.Cost.Path.Ends
public import TTOrder.Clock.Input

/-! A finite alphabet for all instances. The register returns to the left
label after each item. The clock then consumes that label. -/

@[expose] public section
namespace TTOrder.Path

variable {I : Instance}
open scoped Classical

def track (a k : ℕ) : Finset Color :=
  if k = 0 ∨ 4*a+17 < k then ∅ else {itemColor a k}

theorem run_item (x : Bits I) (q : Label) (i : Item I) :
    run x (itemList i) (some (base q)) =
      if ∀ k < 4*I.a i+18, Local x (guardColor q) (some i) k then some (base q) else none := by
  let a := I.a i
  let f := fun k : Fin (4*a+18) =>
    ((.inl (.inr ⟨i,k⟩) : Axis I),itemStep a k.val)
  let u := fun k => pending q (track a k) (value x (some i) (k-1))
  have start : u 0 = base q := by simp [u,pending,track]
  have last : u (4*a+18) = base q := by simp [u,pending,track]
  change run x (List.ofFn f) _ = _
  rw [← start,scan x _ f u (Local x (guardColor q) (some i)),last,start]
  intro k
  have hk := k.isLt
  have hl : track a k.val = before I (some i) k.val := by
    simp only [track,before,stepWord]
    split_ifs <;> first | rfl | omega | (congr 2; omega)
  have hr : track a (k.val+1) = after I (some i) k.val := by
    simp only [track,after,stepWord,steps]
    unfold a
    simp only [Nat.succ_ne_zero,false_or,show 4*I.a i+17 < k.val+1 ↔ ¬ k.val < 4*I.a i+17 by omega, ite_not]
    exact if_congr Iff.rfl rfl rfl
  have hv : value x (some i) k.val = x (.inl (.inr ⟨i,k⟩)) := by
    rw [value,dite_eq_left (by simp only [steps]; omega)]
    rfl
  have sub : (track a k.val : Set Color).Subsingleton := by
    unfold track
    split <;> simp
  have he : itemStep a k.val = itemToken (track a k.val) (track a (k.val+1)) := by
    unfold itemStep track
    simp only [Nat.succ_ne_zero,false_or,show 4*a+17 < k.val+1 ↔ ¬ k.val < 4*a+17 by omega, ite_not,show ¬ 4*a+17 < k.val by omega,or_false]
  simp only [f,u,he,← hv,Nat.add_sub_cancel,item_eval q sub]
  simp only [hl,hr,Local]

theorem run_items (x : Bits I) (q : Label) (l : List (Item I)) :
    run x (l.flatMap itemList) (some (base q)) =
      if ∀ i ∈ l, ∀ k < 4*I.a i+18, Local x (guardColor q) (some i) k
      then some (base q) else none := by
  induction l with
  | nil => simp
  | cons i l ih =>
    simp only [List.flatMap_cons,run_append,run_item,List.forall_mem_cons]
    split <;> simp_all

theorem run_clock (h : Valid3P I) (x : Bits I) (q : Label)
    (hq : q = endpointLabel x false) :
    run x (clockList I) (some (base q)) =
      if ∀ j < clockSteps I - 1, Local x (guardColor q) none (j+1) then
        some (base (guardLabel (guardColor q) (value x none (clockSteps I - 1))))
      else none := by
  let c := guardColor q
  let u := fun k => live c (clockSlot I.B k) (value x none k)
  let f := fun k : Fin (clockSteps I-1) =>
    ((.inl (.inl k) : Axis I),clockStep I.B k.val)
  have start : u 0 = base q := by
    have he : value x none 0 = guardBit q := by simp [value,vertexAt,vertexBit,hq]
    simpa only [u,clockSlot_zero,c,he] using live_label q
  have last : u (clockSteps I-1) =
      base (guardLabel c (value x none (clockSteps I-1))) := by
    simp only [u,last_slot h,live_end]
  change run x (List.ofFn f) _ = _
  rw [← start,scan x _ f u (fun j => Local x c none (j+1)),last]
  intro k
  have hk := k.isLt
  have hv : value x none (k.val+1) = x (.inl (.inl k)) := by
    rw [value,dite_eq_left (by simp only [steps]; omega)]
    simp [vertexAt,vertexBit,show k.val+1 ≠ clockSteps I by omega]
  simp only [f,u,← hv,clockStep,clock_eval,Local,before,after,steps,stepWord,
    show k.val+1 < clockSteps I by omega,ite_true,Nat.succ_ne_zero,ite_false,Nat.add_sub_cancel]

def middle (I : Instance) : Word I :=
  (List.finRange (3*I.m)).flatMap itemList ++ clockList I

def allSteps (I : Instance) : Word I := left I ++ (middle I ++ right I)

theorem all_axes (I : Instance) : (allSteps I).map Prod.fst = inputOrder I := by
  simp only [allSteps,middle,List.map_append,left_axes,right_axes,
    List.map_flatMap,clockList,List.map_ofFn,inputOrder,Input.body]
  simp only [itemList,List.map_ofFn, Function.comp_def,Input.clockWord]
  rfl

theorem final_label (c : Color) (b : Bit) (q : Label) :
    q = guardLabel c b ↔ guardColor q = c ∧ (c = 0 → guardBit q = b) :=
  (by decide : ∀ d v r, r = guardLabel d v ↔ guardColor r = d ∧
    (d = 0 → guardBit r = v)) c b q

theorem all_iff (h : Valid3P I) (x : Bits I) :
    run x (allSteps I) (some 0) = some 0 ↔ ∃ c, Sector c x := by
  have e : (∃ c, Sector c x) ↔
      guardColor (endpointLabel x true) = guardColor (endpointLabel x false) ∧
      Along x (guardColor (endpointLabel x false)) := by
    constructor
    · rintro ⟨c,hc⟩
      obtain ⟨he,ha⟩ := (sector_iff h x c).mp hc
      rw [he false]
      exact ⟨he true,ha⟩
    · rintro ⟨he,ha⟩
      exact ⟨_,(sector_iff h x _).mpr ⟨by rintro (_|_); exact rfl; exact he,ha⟩⟩
  rw [e,allSteps,middle,run_append,run_left,run_append,run_append,run_items]
  simp only [List.mem_finRange,forall_const,Along]
  split
  · rw [run_clock h x _ rfl]
    split
    · rw [run_right,final_label]
      simp_all
    · simp_all
  · simp_all

end TTOrder.Path
