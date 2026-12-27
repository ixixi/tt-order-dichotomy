module

public import TTOrder.Cost.Partial.Basic

/-! A position tuple and a constant-alphabet weight tuple parameterize
every sparse covector, with no sorting or distinctness constraint. -/

@[expose] public section
namespace TTOrder.Partial

open Local Oracle RawBasis
variable {K I : Type} [Field K] {j m : ℕ} {S : Finset K}

def letters (y : Fin j → Option (↥S)) : List K :=
  List.ofFn fun a => ((y a).map Subtype.val).getD 0

theorem choice_iff (z : Symbol K) :
    z ∈ choices S j m ↔ ∃ (x : Fin j → Fin m) (y : Fin j → Option (↥S)),
      z = (key x,letters y) := by
  simp only [choices,weights,List.mem_flatMap,mem_tuples,List.mem_map,Finset.mem_toList,
    Finset.mem_univ,true_and]
  constructor
  · rintro ⟨_,⟨x,rfl⟩,_,⟨y,rfl⟩,rfl⟩
    exact ⟨x,y,rfl⟩
  · rintro ⟨x,y,rfl⟩
    exact ⟨_,⟨x,rfl⟩,_,⟨y,rfl⟩,rfl⟩

def spec (m j : ℕ) (mode : Mode) (z : Symbol K) : SlotTable K j m :=
  fun a b k => probe j mode z a.val b.val k.val

def merge (x : Fin j → Fin m) (y : Fin j → Option (↥S)) : Labels S j m :=
  fun a => (y a).map fun v => (x a,v)

theorem spec_shared (x : Fin j → Fin m) (y : Fin j → Option (↥S)) :
    spec m j (false,false) (key x,letters y) =
      fun _ _ => sparseRead (merge x y) := by
  funext a b k
  simp only [spec,probe,Bool.false_eq_true,ite_false,sum_range,sparseRead]
  apply Finset.sum_congr rfl
  intro i _
  simp only [key,letters,List.getD_eq_getElem?_getD,List.getElem?_ofFn,dite_eq_left i.isLt,
    Option.getD_some,merge]
  cases h : y i <;> simp [Fin.val_inj]

omit [Field K] in
theorem merge_onto (hm : 0 < m) (z : Labels S j m) :
    ∃ (x : Fin j → Fin m) (y : Fin j → Option (↥S)), merge x y = z := by
  refine ⟨fun a => ((z a).map Prod.fst).getD ⟨0,hm⟩,fun a => (z a).map Prod.snd,?_⟩
  funext a
  simp only [merge]
  cases z a <;> rfl

variable [DecidableEq I] {n : I → ℕ}

def flags (L R : Finset I) (i : I) : Mode := (decide (i ∈ L),decide (i ∈ R))

theorem chosen (L R : Finset I) (i : I) (hi : 0 < n i) (u : SlotTable K j (n i)) :
    u ∈ menu n j L R S i ↔
      ∃ z ∈ choices S j (n i), spec (n i) j (flags L R i) z = u := by
  have hx (x : Fin j → Fin (n i)) (y : Fin j → Option (↥S)) :
      (key x,letters y) ∈ choices S j (n i) := (choice_iff _).mpr ⟨x,y,rfl⟩
  by_cases hl : i ∈ L
  · simp only [menu,ite_eq_left hl,Finset.mem_image,Finset.mem_univ,true_and]
    constructor
    · rintro ⟨x,rfl⟩
      exact ⟨_,hx x (fun _ => none),by funext a b k; simp [spec,flags,hl,probe,key,Fin.val_inj]⟩
    · rintro ⟨z,hz,rfl⟩
      obtain ⟨x,y,rfl⟩ := (choice_iff _).mp hz
      exact ⟨x,by funext a b k; simp [spec,flags,hl,probe,key,Fin.val_inj]⟩
  by_cases hr : i ∈ R
  · simp only [menu,ite_eq_right hl,ite_eq_left hr,Finset.mem_image,Finset.mem_univ,true_and]
    constructor
    · rintro ⟨x,rfl⟩
      exact ⟨_,hx x (fun _ => none),by funext a b k; simp [spec,flags,hl,hr,probe,key,Fin.val_inj]⟩
    · rintro ⟨z,hz,rfl⟩
      obtain ⟨x,y,rfl⟩ := (choice_iff _).mp hz
      exact ⟨x,by funext a b k; simp [spec,flags,hl,hr,probe,key,Fin.val_inj]⟩
  simp only [menu,ite_eq_right hl,ite_eq_right hr,Finset.mem_image,Finset.mem_univ,true_and,
    flags,decide_eq_false hl,decide_eq_false hr]
  constructor
  · rintro ⟨z,rfl⟩
    obtain ⟨x,y,rfl⟩ := merge_onto hi z
    exact ⟨_,hx x y,spec_shared x y⟩
  · rintro ⟨z,hz,rfl⟩
    obtain ⟨x,y,rfl⟩ := (choice_iff _).mp hz
    exact ⟨merge x y,(spec_shared x y).symm⟩

end TTOrder.Partial
