module

public import TTOrder.Cost.SweepWork.Arithmetic

/-! Enumerators for the dense sweep. Repeated probes need not be
identified. They are counted, generated and scanned as separate rows. -/

@[expose] public section
namespace TTOrder.SweepWork
open Oracle

variable {K I X : Type} {n : I → ℕ} {j m p : ℕ} [Field K]

abbrev Inverses (j : ℕ) :=
  { x : (Fin j → Fin j) × (Fin j → Fin j) //
    (∀ i, x.2 (x.1 i) = i) ∧ ∀ i, x.1 (x.2 i) = i }

def inversePairs (j : ℕ) : Inverses j ≃ Equiv.Perm (Fin j) where
  toFun x := ⟨x.1.1,x.1.2,x.2.1,x.2.2⟩
  invFun σ := ⟨(σ,σ.symm),σ.left_inv,σ.right_inv⟩
  left_inv _ := rfl
  right_inv _ := rfl

scoped instance permEnum (j : ℕ) : FinEnum (Equiv.Perm (Fin j)) :=
  FinEnum.ofEquiv _ (inversePairs j).symm

scoped instance optEnum [FinEnum X] : FinEnum (Option X) :=
  FinEnum.ofEquiv _ (Equiv.optionEquivSumPUnit.{0,0} X)

abbrev enum (X : Type) [FinEnum X] := FinEnum.toList X

theorem enum_size (X : Type) [FinEnum X] [Fintype X] :
    (enum X).length = Fintype.card X := by
  simp [enum,FinEnum.toList,FinEnum.card_eq_fintypeCard]

theorem enum_sum [FinEnum X] [Fintype X] (f : X → Term K) :
    (Term.sum (enum X) f).eval = ∑ i, (f i).eval := by
  rw [Term.eval_sum,← List.sum_toFinset _ FinEnum.nodup_toList]
  have h : (enum X).toFinset = Finset.univ := by ext; simp [enum]
  rw [show (FinEnum.toList X).toFinset = Finset.univ from h]

theorem enum_prod [FinEnum X] [Fintype X] (f : X → Term K) :
    (Term.prod (enum X) f).eval = ∏ i, (f i).eval := by
  rw [Term.eval_prod,← List.prod_toFinset _ FinEnum.nodup_toList]
  have h : (enum X).toFinset = Finset.univ := by ext; simp [enum]
  rw [show (FinEnum.toList X).toFinset = Finset.univ from h]

abbrev Probe (K : Type) (j m : ℕ) := SlotTable (Term K) j m

def values (u : Probe K j m) : SlotTable K j m := fun a b t => (u a b t).eval

def labelValue {S : Finset K} (x : Labels S j m) (v : Fin m) (i : Fin j) : K :=
  match x i with
  | none => 0
  | some (b,a) => if v = b then a.val else 0

def sparse {S : Finset K} (x : Labels S j m) : Probe K j m :=
  fun _ _ v => Term.sum (enum (Fin j)) (fun i => .val (labelValue x v i))

theorem values_sparse {S : Finset K} (x : Labels S j m) :
    values (sparse x) = fun _ _ => sparseRead x := by
  funext a b v
  rw [values,sparse,enum_sum]
  rfl

variable [DecidableEq I] [DecidableEq K]

/-- Enumerate grid positions, never comparing field elements to
construct or deduplicate the labels. -/
abbrev Positions (g j m : ℕ) := Fin j → Option (Fin m × Fin g)

def labelAt (l : List K) (x : Positions l.length j m) : Labels l.toFinset j m :=
  fun i => (x i).map fun a =>
    (a.1,⟨l.get a.2,List.mem_toFinset.mpr (l.get_mem a.2)⟩)

omit [Field K] in
theorem labels_onto (l : List K) :
    Function.Surjective (labelAt (j := j) (m := m) l) := by
  have hx (a : ↥l.toFinset) : ∃ i, l.get i = a.val :=
    List.mem_iff_get.mp (List.mem_toFinset.mp a.property)
  choose idx he using hx
  intro y
  refine ⟨fun t => (y t).map fun a => (a.1,idx a.2),?_⟩
  funext t
  dsimp only [labelAt]
  cases y t with
  | none => rfl
  | some a =>
    simp only [Option.map_some,Option.some.injEq]
    exact Prod.ext rfl (Subtype.ext (he a.2))

def probes (n : I → ℕ) (j : ℕ) (L R : Finset I) (l : List K) (i : I) :
    List (Probe K j (n i)) :=
  if i ∈ L then
    (enum (Fin j → Fin (n i))).map fun r a _ b => .val (if b = r a then 1 else 0)
  else if i ∈ R then
    (enum (Fin j → Fin (n i))).map fun r _ a b => .val (if b = r a then 1 else 0)
  else
    (enum (Positions l.length j (n i))).map fun x => sparse (labelAt l x)

theorem probes_spec (L R : Finset I) (l : List K) (i : I) (u : SlotTable K j (n i)) :
    u ∈ menu n j L R l.toFinset i ↔ ∃ t ∈ probes n j L R l i, values t = u := by
  unfold menu probes
  split
  · simp [enum]; rfl
  split
  · simp [enum]; rfl
  · simp only [Finset.mem_image,Finset.mem_univ,true_and,List.mem_map,enum,
      FinEnum.mem_toList]
    constructor
    · rintro ⟨x,rfl⟩
      obtain ⟨z,rfl⟩ := labels_onto l x
      exact ⟨_,⟨z,rfl⟩,values_sparse _⟩
    rintro ⟨t,⟨z,rfl⟩,rfl⟩
    exact ⟨_,(values_sparse _).symm⟩

theorem probes_size (n : I → ℕ) (L R : Finset I) (l : List K) (h : j < l.toFinset.card) (i : I) :
    (probes n j L R l i).length ≤ (n i * l.length + 1)^j := by
  have hle : n i ≤ n i * l.length + 1 := by
    have hh := List.toFinset_card_le l
    have := Nat.mul_le_mul_left (n i) (show 1 ≤ l.length by omega)
    omega
  unfold probes
  split
  · rw [List.length_map,enum_size]
    simpa using Nat.pow_le_pow_left hle j
  split
  · rw [List.length_map,enum_size]
    simpa using Nat.pow_le_pow_left hle j
  · rw [List.length_map,enum_size]
    simp [Positions]

theorem probe_ops {L R : Finset I} {l : List K} {i : I} {u : Probe K j (n i)}
    (h : u ∈ probes n j L R l i) (a b : Fin j) (v : Fin (n i)) :
    (u a b v).ops ≤ j := by
  unfold probes at h
  split at h
  · obtain ⟨r,_,rfl⟩ := List.mem_map.mp h
    exact Nat.zero_le _
  split at h
  · obtain ⟨r,_,rfl⟩ := List.mem_map.mp h
    exact Nat.zero_le _
  · obtain ⟨r,_,rfl⟩ := List.mem_map.mp h
    refine (Term.sum_ops _ (c := 0) (fun _ => le_rfl)).trans ?_
    rw [enum_size,Fintype.card_fin,Nat.mul_one]

end TTOrder.SweepWork
