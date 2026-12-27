module

public import TTOrder.Cost.FlatAux.Rank

/-! Correctness of the raw auxiliary solver over any scalar extension.
The returned names are exactly the original axes. Neither of the two
artificial endpoints can occur in a successful word. -/

@[expose] public section
namespace TTOrder.FlatAux
open Auxiliary Product Encoding

variable {K F : Type} [Field K] [Field F] {d j m p q : ℕ} {n : Fin d → ℕ}
  {L R B : Finset (Fin d)} {z : FlatPivot.Raw K} {w : List (Fin d)}

theorem decode_correct {s : Finset (Fin d) → ℕ} {r : Finset (Axis (Fin d)) → ℕ}
    (he : ∀ Q, r (cut Q) = s Q) {o : Option (List (Axis (Fin d)))}
    (hc : Search.Correct r start (cut B) o) :
    Search.Correct s ∅ B (o.map decode) ∧
      Queue.word (view d) o = ((o.map decode).map fun w => w.map Fin.val).toList := by
  cases o with
  | none =>
    have hn := hc.2.mp rfl
    refine ⟨⟨fun _ h => by contradiction,iff_of_true rfl ?_⟩,rfl⟩
    rintro ⟨w,hw⟩
    exact hn ⟨_,(walk_iff he w).mpr hw⟩
  | some u =>
    have hu := hc.1 u rfl
    have hw : Walk s 4 ∅ B (decode u) := (walk_iff he _).mp (by rw [map_decode hu]; exact hu)
    refine ⟨⟨?_,iff_of_false (by simp) (not_not.mpr ⟨_,hw⟩)⟩,?_⟩
    · intro w h
      obtain rfl := Option.some.inj h
      exact hw
    · change [u.map (name d)] = [(decode u).map Fin.val]
      conv_lhs => rw [← map_decode hu,List.map_map]
      rfl

theorem correct_for (a : Ranker K) (φ : K →+* F) (C : Extended K n)
    {W : ℕ} (hw : C.Bounded W) {f : Product.Placement.Labels n → Mat F}
    (hs : (fun x => φ (C.eval x)) = tensor f) (hone : f (fun _ => none) = 1)
    {s : Finset (Fin d) → ℕ} (he : ∀ Q, cutRank (tensor f) (cut Q) = s Q) (b : Queue.Word)
    (hb : RawBasis.side d b = B) :
    ∃ o, Search.Correct s ∅ B o ∧
      FlatHigh.solve (List.range (d+2)) (a.ask (Flat.data C)) [d] (goal d b) =
        (o.map fun w => w.map Fin.val).toList := by
  have hr : cutRank C.eval = cutRank (tensor f) := by
    rw [← hs]
    exact funext fun S => (cutRank_map _ S φ).symm
  have h := a.correct C hw
  rw [hr] at h
  have hl : HighRules (cutRank (tensor f)) start (cut B) :=
    high_crossing (partial_eq hone B).ge
  obtain ⟨o,hc,ho⟩ := FlatHigh.solve_correct (v := view d) h hl
  obtain ⟨h₁,h₂⟩ := decode_correct he hc
  rw [ground,start_eq,← hb,goal_eq] at ho
  exact ⟨_,h₁,ho.trans h₂⟩

theorem solve_correct (a : Ranker K) (φ : K →+* F) (C : Train K n (List.finRange d) 1)
    {W : ℕ} (hc : C.Bounded W) (l r b : Queue.Word)
    (hl : RawBasis.side d l = L) (hr : RawBasis.side d r = R) (hb : RawBasis.side d b = B)
    {D : Prepare.Data K n L R j} {hd : Disjoint L R}
    (hz : FlatPivot.Represents z D) (hv : D.Valid C.eval hd)
    {H U : Finset (Finset (Fin d))} {A : Subalgebra F (Matrix (Fin j) (Fin j) F)}
    (hf : UniformFamily (over φ hv).V H U A) (hu : B ∈ U)
    {O : Output K} {t : Three F A} (ho : Realizes φ O (over φ hv) t) :
    ∃ o, Search.Correct (Selection.test hf B t.kind) ∅ B o ∧
      solve a j (Flat.data C) l r b z O = (o.map fun w => w.map Fin.val).toList := by
  obtain ⟨f,hf',hone,he⟩ := value_eq φ C hz hv hf hu ho
  rw [solve,build_eq,hl,hr,hb,Flat.length,List.length_finRange]
  exact correct_for a φ _ (Batch.bounded _ _ _ (Compressed.channels_pos t) hc)
    hf' hone he b hb

end TTOrder.FlatAux
