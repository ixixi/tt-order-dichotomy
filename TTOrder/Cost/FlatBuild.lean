module

public import TTOrder.Cost.FlatBuild.Assemble

/-! Serialization of the minimal positive bond profile in the new
order. The all-zero input needs no nonzero minor. -/

@[expose] public section
namespace TTOrder.FlatBuild

open Encoding Recover RawBasis Finset
variable {K : Type} [Field K] {b : ℕ} {X : Input K} {eval : Value K} {f : Finder}
  {v : List (Fin X.d)} {c : Code K}

theorem realizes (he : Accurate X.eval eval) (hf : Finds X.eval b f) (hb : 1 ≤ b)
    (hv : Fits X.eval b v) :
    ∃ U : Train K X.n v 1,
      run eval f b (dims X) (v.map Fin.val) = Flat.data U ∧ U.eval = X.eval ∧
      ∀ t ≤ v.length, U.bond t = max 1 (cutRank X.eval (v.take t).toFinset) := by
  have hn := Height.order_ne_nil hv
  rw [run_eq]
  by_cases h : X.eval = 0
  · have hz : (f []).1 = 0 := by rw [(hf []).1,h,cutRank_zero,zero_min]
    rw [decide_eq_true hz]
    refine ⟨Train.zeros v,empty_stream _ _ _ _ _,(Train.zeros_eval hn).trans h.symm,?_⟩
    intro t _
    simp [Train.zeros_bond,h,cutRank_zero]
  have hp := cutRank_pos h (side X.d [])
  have hz : (f []).1 ≠ 0 := ((hf []).1.symm ▸ lt_min hp hb : 0 < (f []).1).ne'
  rw [decide_eq_false hz]
  have h0 : side X.d [] = ∅ := by ext; simp [side]
  let A : Fin 1 → Cells X.n (side X.d []) := fun _ i => ⟨0,X.positive i⟩
  have ha : Before (left f []) A := by
    refine ⟨rfl,?_⟩
    intro a i hi
    simp [h0] at hi
  have hwalk : Walk (cutRank X.eval) b (side X.d []) univ v := by
    rw [h0]; exact (walk_univ_iff _ hb).mpr hv
  obtain ⟨U,hu,he',hw⟩ := assemble he hf h [] v hn hwalk A ha
  refine ⟨U,hu,?_,?_⟩
  · funext x
    refine (he' x 0).trans (congrArg X.eval ?_)
    funext i
    simp [fill,h0]
  · intro t ht
    rcases Nat.eq_zero_or_pos t with rfl|hp
    · simp [Train.bond,max_eq_left (cutRank_empty_le_one X.eval)]
    rw [hw t hp ht,h0,cutAt,empty_union,max_eq_right (cutRank_pos h _)]

def Represents (r : Reader c) (X : Input K) (b : ℕ) (v : List (Fin X.d)) (s : Bits) : Prop :=
  ∃ U : Train K X.n v 1, s = encode c U ∧ U.eval = X.eval ∧ U.Bounded b ∧
    (∀ t ≤ v.length, U.bond t = max 1 (cutRank X.eval (v.take t).toFinset)) ∧
    ∃ Y : Input K, ∃ g : Fin Y.d ≃ Fin X.d, ∃ h : ∀ j, Y.n j = X.n (g j),
      (List.finRange Y.d).map g = v ∧ Input.decode r s = some Y ∧
      (∀ t, Y.train.bond t = U.bond t) ∧
      ∀ x : Coord X.n, Y.eval (reindex g h x) = X.eval x

theorem writes (r : Reader c) (he : Accurate X.eval eval) (hf : Finds X.eval b f) (hb : 1 ≤ b)
    (hv : Fits X.eval b v) :
    Represents r X b v (Flat.write c (run eval f b (dims X) (v.map Fin.val))) := by
  obtain ⟨U,hu,he',hw⟩ := realizes he hf hb hv
  have hU : U.Bounded b := by
    intro t ht
    rw [hw t ht]
    refine ⟨lt_max_of_lt_left (by decide),max_le hb ?_⟩
    simpa [cutAt] using ((walk_univ_iff _ hb).mpr hv).2.2.2 t ht
  rw [hu,Flat.write_data]
  refine ⟨U,rfl,he',hU,hw,?_⟩
  obtain ⟨Y,g,h,ho,hd,hb,ht⟩ := decode_order r U (Height.order_ne_nil hv) hv.1 hv.2.1
    X.positive (fun t h => (hU t h).1)
  exact ⟨Y,g,h,ho,hd,hb,fun x => (ht x).trans (congrFun he' x)⟩

end TTOrder.FlatBuild
