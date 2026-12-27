module

public import TTOrder.Cost.Partial.Check

/-! A labelled partial-cut sweep. Each surviving row stores the
coordinate and weight tuples chosen for each processed axis. -/

@[expose] public section
namespace TTOrder.FlatPivot

open RawBasis Height Partial

abbrev Raw (K : Type) := List (Partial.Symbol K)
abbrev Pool (K : Type) := List (List K × Raw K)

variable {K : Type} [Field K]

def pos (u : Raw K) (i a : ℕ) : ℕ := (u.getD i default).1.getD a 0

def weight (j : ℕ) (u : Raw K) (i k : ℕ) : K :=
  probe j (false,false) (u.getD i default) 0 0 k

noncomputable def candidates (S : Finset K) (j : ℕ) (t : Layer K) (A : Pool K) : Pool K :=
  (choices S j t.1.1).flatMap fun z => A.map (fun a => (Partial.push j t z a.1,z::a.2))

noncomputable def retain (n : ℕ) (A : Pool K) : Pool K :=
  ((List.range A.length).filter (raises (A.map Prod.fst) n)).map (fun i => A.getD i ([],[]))

noncomputable def update (S : Finset K) (j : ℕ) (t : Layer K) (A : Pool K) : Pool K :=
  retain (keys j t.1.2.1).length (candidates S j t A)

noncomputable def beginAt (K : Type) [Field K] (j : ℕ) : Pool K :=
  [((keys j 1).map (fun _ => 1),[])]

noncomputable def travel (S : Finset K) (j : ℕ) (keep : Pool K → Pool K) (l : List (Layer K)) :=
  l.foldr (fun t A => keep (update S j t A)) (beginAt K j)

noncomputable def witness [DecidableEq K] (S : Finset K) (j : ℕ) (keep : Pool K → Pool K)
    (u : Flat.Data K) (l r : List ℕ) : Raw K :=
  (((travel S j keep (layers u l r)).filter fun a => !(decide (signSum j a.1 = 0))).map Prod.snd).getD 0 []

def Guard (P : K → Prop) (S : Finset K) (j N : ℕ) (keep : Pool K → Pool K) : Prop :=
  ∀ A, A.length ≤ maxRank j N →
    (∀ a ∈ A, a.1.length ≤ maxRank j N ∧ (∀ x ∈ a.1, P x) ∧
      a.2.length ≤ N ∧ ∀ z ∈ a.2, ∃ m ≤ N, z ∈ choices S j m) → keep A = A

theorem subset (n : ℕ) (A : Pool K) : retain n A ⊆ A := by
  intro a h
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp h
  have hh := List.mem_range.mp (List.mem_filter.mp hi).1
  simp [List.getD_eq_getElem?_getD,hh]

theorem rows_retain (n : ℕ) (A : Pool K) :
    (retain n A).map Prod.fst = RawBasis.select (A.map Prod.fst) n := by
  rw [retain,RawBasis.select,first,List.length_map,List.map_map]
  apply List.map_congr_left
  intro i hi
  have hh := List.mem_range.mp (List.mem_filter.mp hi).1
  simp [List.getD_eq_getElem?_getD,hh]

theorem rows_update (S : Finset K) (j : ℕ) (t : Layer K) (A : Pool K) :
    (update S j t A).map Prod.fst = Partial.step S j t (A.map Prod.fst) := by
  rw [update,Partial.step,rows_retain]
  simp only [candidates,generate,List.map_flatMap,List.map_map,Function.comp_def]

end TTOrder.FlatPivot
