module

public import TTOrder.Cost.RawBasis.Passes
public import TTOrder.Cost.Local.Write

/-! Keep the assignment that produced each selected row. A label consists
of one tuple of physical indices per processed axis, in input order. -/

@[expose] public section
namespace TTOrder.Labelled

open Local RawBasis Height
variable {K : Type} [Field K]

abbrev Label := List (List ℕ)
abbrev Pool (K : Type) := List (List K × Label)

noncomputable def candidates (j : ℕ) (t : Tile K) (A : Pool K) : Pool K :=
  (tuples j t.1.1).flatMap fun z => A.map (fun a => (push j t.1 t.2 z a.1,z::a.2))

noncomputable def retain (n : ℕ) (A : Pool K) : Pool K :=
  ((List.range A.length).filter (raises (A.map Prod.fst) n)).map (fun i => A.getD i ([],[]))

noncomputable def update (j : ℕ) (t : Tile K) (A : Pool K) : Pool K :=
  retain (keys j t.1.2.1).length (candidates j t A)

noncomputable def beginAt (K : Type) [Field K] (j : ℕ) : Pool K :=
  [((keys j 1).map (fun _ => 1),[])]

noncomputable def travel (j : ℕ) (keep : Pool K → Pool K) (l : List (Tile K)) :=
  l.foldr (fun t A => keep (update j t A)) (beginAt K j)

noncomputable def witness [DecidableEq K] (j : ℕ) (keep : Pool K → Pool K)
    (u : Flat.Data K) (s : List ℕ) : Label :=
  (((travel j keep (tiles u s)).filter fun a => !(decide (signSum j a.1 = 0))).map Prod.snd).getD 0 []

def Guard (P : K → Prop) (j N : ℕ) (keep : Pool K → Pool K) : Prop :=
  ∀ A, A.length ≤ maxRank j N →
    (∀ a ∈ A, a.1.length ≤ maxRank j N ∧ (∀ x ∈ a.1, P x) ∧
      a.2.length ≤ N ∧ ∀ z ∈ a.2, Digits j N z) → keep A = A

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

theorem rows_candidates (j : ℕ) (t : Tile K) (A : Pool K) :
    (candidates j t A).map Prod.fst = extend j t (A.map Prod.fst) := by
  simp only [candidates,extend,List.map_flatMap,List.map_map,Function.comp_def]

theorem rows_update (j : ℕ) (t : Tile K) (A : Pool K) :
    (update j t A).map Prod.fst = step j t (A.map Prod.fst) := by
  rw [update,step,rows_retain,rows_candidates]

end TTOrder.Labelled
