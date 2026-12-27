module

public import TTOrder.Cost.Local.Size
public import TTOrder.Cost.Flat.Decode
public import TTOrder.Cost.Fixed.Legal

/-! Canonical tuples for loops of fixed depth and variable ranges. -/

@[expose] public section
namespace TTOrder.Local

def tuples : ℕ → ℕ → List (List ℕ)
  | 0,_ => [[]]
  | j+1,n => (List.range n).flatMap fun x => (tuples j n).map (x :: ·)

variable {j n : ℕ}

def key (v : Fin j → Fin n) : List ℕ := List.ofFn fun i => (v i).val

theorem key_injective : Function.Injective (key (j := j) (n := n)) := by
  intro f g h
  have e := List.ofFn_injective h
  exact funext fun i => Fin.ext (congrFun e i)

@[simp] theorem digit (v : Fin j → Fin n) (a : Fin j) :
    (key v).getD a.val 0 = (v a).val := by
  simp [key,List.getD_eq_getElem?_getD]

theorem mem_tuples (x : List ℕ) : x ∈ tuples j n ↔ ∃ v : Fin j → Fin n, key v = x := by
  induction j generalizing x with
  | zero =>
    simp only [tuples,List.mem_singleton]
    exact ⟨by rintro rfl; exact ⟨Fin.elim0,by simp [key]⟩,
      by rintro ⟨v,rfl⟩; simp [key]⟩
  | succ j ih =>
    simp only [tuples,List.mem_flatMap,List.mem_range,List.mem_map,ih]
    constructor
    · rintro ⟨a,ha,_,⟨f,rfl⟩,rfl⟩
      exact ⟨Fin.cons (α := fun _ => Fin n) ⟨a,ha⟩ f,by simp [key,List.ofFn_succ]⟩
    · rintro ⟨v,rfl⟩
      exact ⟨(v 0).val,(v 0).isLt,key (fun i : Fin j => v i.succ),
        ⟨_,rfl⟩,by simp [key,List.ofFn_succ]⟩

theorem nodup_tuples (j n : ℕ) : (tuples j n).Nodup := by
  induction j with
  | zero => simp [tuples]
  | succ j ih =>
    rw [tuples,List.nodup_flatMap]
    refine ⟨fun _ _ => ih.map (by intro x y e; simpa using e),?_⟩
    apply List.nodup_range.imp
    intro a b h l ha hb
    obtain ⟨x,_,hx⟩ := List.mem_map.mp ha
    obtain ⟨y,_,hy⟩ := List.mem_map.mp hb
    exact h (List.cons.inj (hx.trans hy.symm)).1

theorem all_tuples (f : List ℕ → Bool) :
    (tuples j n).all f = true ↔ ∀ v : Fin j → Fin n, f (key v) = true := by
  simp only [List.all_eq_true,mem_tuples]
  exact ⟨fun h v => h _ ⟨v,rfl⟩,by rintro h _ ⟨v,rfl⟩; exact h v⟩

theorem sum_tuples {K : Type} [AddCommMonoid K] (f : List ℕ → K) :
    ((tuples j n).map f).sum = ∑ v : Fin j → Fin n, f (key v) := by
  rw [← List.sum_toFinset _ (nodup_tuples j n)]
  symm
  apply Finset.sum_bij (fun v _ => key v)
  · exact fun v _ => List.mem_toFinset.mpr ((mem_tuples _).mpr ⟨v,rfl⟩)
  · exact fun _ _ _ _ h => key_injective h
  · intro l hl
    obtain ⟨v,h⟩ := (mem_tuples _).mp (List.mem_toFinset.mp hl)
    exact ⟨v,Finset.mem_univ _,h⟩
  · exact fun _ _ => rfl

theorem all_range (f : ℕ → Bool) :
    (List.range n).all f = true ↔ ∀ i : Fin n, f i.val = true := by
  simp only [List.all_eq_true,List.mem_range]
  exact ⟨fun h i => h _ i.isLt,fun h i hi => h ⟨i,hi⟩⟩

theorem sum_range {K : Type} [AddCommMonoid K] (f : ℕ → K) :
    ((List.range n).map f).sum = ∑ i : Fin n, f i.val := by
  rw [← Fixed.range_pos,List.map_map,← List.sum_toFinset _ (List.nodup_finRange n),
    List.toFinset_finRange]
  rfl

end TTOrder.Local
