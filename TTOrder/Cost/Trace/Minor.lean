module

public import TTOrder.Cost.Trace.Sound

/-! Extract an actual minor. At j = 1 even the empty cut can therefore
supply a coordinate of a nonzero tensor. -/

@[expose] public section
namespace TTOrder.Labelled

open Local RawBasis Oracle Fixed Encoding
variable {K : Type} [Field K] [DecidableEq K] {j : ℕ} {P : K → Prop}
  {keep : Pool K → Pool K} {c : Code K} {s : Bits} {X : Input K}

theorem witness_eq (r : Reader c) (h : Input.decode r s = some X)
    (p : List ℕ) (hs : Throughout P (side X.d p) j X.train)
    (hg : Guard P j s.length keep) (hk : j ≤ cutRank X.eval (side X.d p)) :
    ∃ u : Choices X.n j, witness j keep (Flat.data X.train) p = label (List.finRange X.d) u ∧
      (values X.eval (side X.d p) u).det ≠ 0 := by
  obtain ⟨hd,hn,_,hb,_⟩ := Input.read_bounds r h
  have hw (t : ℕ) (ht : t ≤ (List.finRange X.d).length) := (hb t (by simpa using ht)).2
  let S := side X.d p
  let A := travel j keep (track S X.train)
  have ht : Tracks j X.train S A := tracks S X.train (List.nodup_finRange _)
    (fun i _ => ⟨0,X.positive i⟩) hs hw (by simpa) hn hg
  have ha := generates S X.train (List.nodup_finRange _) (fun i _ => ⟨0,X.positive i⟩)
    hs hw (guard := id) (fun _ _ _ _ => rfl)
  rw [← ht.rows] at ha
  have ex : ∃ a ∈ A, signSum j a.1 ≠ 0 := by
    by_contra! hall
    obtain ⟨u,hu⟩ := (cutRank_iff X.eval _ _).mp hk
    apply hu
    rw [Input.eval,← point_readout]
    apply ha.detects
    intro v hv
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hv
    rw [← score]
    exact hall _ ha
  let L := A.filter fun a => !(decide (signSum j a.1 = 0))
  have hl : L ≠ [] := by
    obtain ⟨a,ha,hx⟩ := ex
    exact List.ne_nil_of_mem (show a ∈ L by simp [L,ha,hx])
  have hm : L.head hl ∈ L := List.head_mem hl
  obtain ⟨hm,he⟩ := List.mem_filter.mp hm
  obtain ⟨u,_,_,hu,hx⟩ := ht.trace _ hm
  refine ⟨u,?_,?_⟩
  · rw [witness,tiles_eq,← hu]
    change (L.map Prod.snd).getD 0 [] = (L.head hl).2
    exact (show ∀ (l : Pool K) (hh : l ≠ []), (l.map Prod.snd).getD 0 [] = (l.head hh).2 by
      intro l h; cases l with
      | nil => contradiction
      | cons a l => rfl) L hl
  · rw [Input.eval,← point_readout,← hx,← score]
    simpa using he

end TTOrder.Labelled
