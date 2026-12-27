module

public import TTOrderMachine.Length
public import TTOrderMachine.Verify
public import TTOrderMachine.Restricted
public import TTOrder.Cost.Fixed.Codec.Decode

/-! Both the deterministic core descriptions and the order are supplied.
Re-encoding the letters checks the entire original string. -/

@[expose] public section
namespace TTOrder.Fixed

open Cslib.Encoding Turing.MultiTapeTM ComputableInPolyTime
open TTOrder.Encoding

variable {K : Type} [Field K] {c : Encoding.Code K}

noncomputable def check (c : Encoding.Code K) (b : ℕ)
    (z : List Bool × Witness (b-3) (b+1)) : Bool :=
  decide (z.1 = pack c z.2.1) && eligible K b z.2.1 z.2.2

theorem check_time (c : Encoding.Code K) (b : ℕ) :
    ComputableInPolyTime (check c b)
      (encProd encBits (encWitness (b-3) (b+1))) encBool := by
  unfold check
  exact bool_and' (decide_eq' (fst' id') ((pack_time c).comp (fst' (snd' id'))))
    ((eligible_time K b).comp (snd' id'))

theorem pack_iff (r : Encoding.Reader c) (b : ℕ) (hb : 5 ≤ b)
    (u : List (Letter (b-3) (b+1))) (hl : 14 < u.length) :
    pack c u ∈ restrictedLanguage r b ↔ ∃ p, eligible K b u p = true := by
  let : NeZero (b-3) := ⟨by omega⟩
  obtain ⟨X,hx,hn,hd,hw,e,heq,he,ht⟩ := decode_pack r u (by omega)
  have hlen : X.d = u.length := by
    simpa only [List.length_map,List.length_finRange] using congrArg List.length heq
  have hf : Fits X.eval (b+1) (List.finRange X.d) := by
    refine ⟨List.nodup_finRange _,List.toFinset_finRange _,fun t h₁ h₂ => ?_⟩
    rw [List.length_finRange] at h₂
    refine (X.train.cutRank_le_bond (List.nodup_finRange _) t).trans ?_
    rw [hw,ite_eq_left ⟨h₁,h₂⟩]
  have hr : cutRank X.eval ((List.finRange X.d).take 14).toFinset =
      cutRank (checkTensor K u) ((List.finRange u.length).take 14).toFinset := by
    rw [cutRank_reindex e he ht,← List.toFinset_map,List.map_take,heq]
  rw [eligible_exists K b (by omega),← hr,← hasOrder_reindex e he ht]
  constructor
  · rintro ⟨Y,hy,hs,ho⟩
    obtain rfl := Option.some.inj (hy.symm.trans hx)
    exact ⟨hl,hs.2.2.2.2.2.ge,ho⟩
  · rintro ⟨_,hrank,ho⟩
    have lt : 14 < (List.finRange X.d).length := by
      rw [List.length_finRange,hlen]
      exact hl
    exact ⟨X,hx,⟨by omega,hn,hd,hw,hf,le_antisymm (hf.2.2 14 (by decide) lt) hrank⟩,ho⟩

theorem sound (r : Encoding.Reader c) (b : ℕ) (hb : 5 ≤ b) (x : List Bool)
    (w : Witness (b-3) (b+1)) (h : check c b (x,w) = true) :
    x ∈ restrictedLanguage r b := by
  simp only [check,Bool.and_eq_true,decide_eq_true_eq] at h
  have hl := ((eligible_iff K b (by omega) _ _).mp h.2).1
  rw [h.1,pack_iff r b hb _ hl]
  exact ⟨_,h.2⟩

theorem length_of_check (b : ℕ) (x : List Bool)
    (w : Witness (b-3) (b+1)) (h : check c b (x,w) = true) :
    (encWitness (b-3) (b+1) w).length ≤ (witnessBound (b-3) (b+1)).eval x.length := by
  simp only [check,Bool.and_eq_true,decide_eq_true_eq,eligible] at h
  rw [h.1]
  exact witness_length w.1 w.2 h.2.1.2 (length_le_pack c w.1)

end TTOrder.Fixed
