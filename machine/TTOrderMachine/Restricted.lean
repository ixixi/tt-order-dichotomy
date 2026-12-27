module

public import TTOrderMachine.Hard

/-! Restrictions on the input *after* decoding the output of the machine.
The prescribed bonds are accompanied by an actual rank witness. -/

@[expose] public section
namespace TTOrder

open Cslib.Complexity Cslib.Encoding Encoding

variable {K : Type} [Field K] {c : Code K}

def Supplied (b : ℕ) (X : Encoding.Input K) : Prop :=
  14 < X.d ∧ (∀ j, X.n j = b-3) ∧ X.train.Deterministic ∧
  (∀ j, X.train.bond j = if 0 < j ∧ j < X.d then b+1 else 1) ∧
  Fits X.eval (b+1) (List.finRange X.d) ∧
  cutRank X.eval ((List.finRange X.d).take 14).toFinset = b+1

open scoped Classical in
theorem decoded_hardMap (s : Encoding.Bits) (t : ℕ) :
    let J := (Unary.total s).val
    let a := if ∃ f, Packing J f then 5+t else 6+t
    ∃ w : List (Axis J), ∀ (F : Type) [Field F] (code : Code F) (r : Reader code),
      ∃ X : Encoding.Input F, ∃ e : Fin X.d ≃ Axis J,
        Encoding.Input.decode r (hardMap code t s) = some X ∧
        (List.finRange X.d).map e = inputOrder J ∧ Supplied (5+t) X ∧
        Fits X.eval a (w.map e.symm) ∧ Optimum X.eval a := by
  classical
  let J := (Unary.total s).val
  have h : Valid3P J := (Unary.total s).property
  obtain ⟨w,hw⟩ := Path.concrete_gap h t
  refine ⟨w,fun F _ code r => ?_⟩
  obtain ⟨hd,hb,_,hf,hr,ho,ha⟩ := hw F
  let C := (Path.concrete F J).pad t
  have hc := Path.concrete_axes J
  have hm : ∀ j : Axis J, 0 < (fun _ : Axis J => 2+t) j := fun _ => by dsimp; omega
  obtain ⟨X,e,he,heq,hx,hbonds,ht⟩ := decode_order r C (List.cons_ne_nil _ _)
    (by rw [hc]; exact hf.1) (by rw [hc]; exact hf.2.1) hm (fun _ hi => (hb _ hi).1)
  have det := decode_deterministic r C hm (fun _ hi => (hb _ hi).1) hd e heq hx
  rw [hc] at heq
  have hl := congrArg List.length heq
  rw [List.length_map,List.length_finRange] at hl
  rw [hardMap_eq]
  refine ⟨X,e,hx,heq,?_,?_,(optimum_reindex e he ht _).mpr ha⟩
  · rw [Supplied,show 5+t+1=6+t by omega,show 5+t-3=2+t by omega]
    refine ⟨hl.symm ▸ (inputOrder_fourteen F h).1,he,det,fun j => ?_,?_,?_⟩
    · rw [hbonds,hl]
      exact (Path.concrete_padded F J t).2.2 j
    · rw [fits_reindex e he ht,heq]
      exact hf
    · rw [cutRank_reindex e he ht,← List.toFinset_map,List.map_take,heq]
      exact hr
  · rw [fits_reindex e he ht]
    simpa [List.map_map] using ho

def restrictedLanguage (r : Reader c) (b : ℕ) : Set (List Bool) :=
  {s | ∃ X, Encoding.Input.decode r s = some X ∧ Supplied b X ∧ HasOrder X.eval b}

theorem hardMap_restricted_iff (r : Reader c) (t : ℕ) (s : Encoding.Bits) :
    s ∈ ThreePartitionCompat.unaryLanguage ↔ hardMap c t s ∈ restrictedLanguage r (5+t) := by
  obtain ⟨_,hw⟩ := decoded_hardMap s t
  obtain ⟨X,_,hx,_,hs,_⟩ := hw K c r
  rw [hardMap_iff r t]
  change Encoding.Accepts r _ _ ↔ _
  rw [accepts_iff_of_decode r hx]
  constructor
  · exact fun h => ⟨X,hx,hs,h⟩
  · rintro ⟨Y,hy,_,h⟩
    exact Option.some.inj (hy.symm.trans hx) ▸ h

theorem restricted_hard (r : Reader c) (b : ℕ) (hb : 5 ≤ b) :
    NPHard encBits (restrictedLanguage r b) := by
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le hb
  apply ThreePartitionCompat.unary_npComplete.2.trans
  exact ⟨hardMap c t,hardMap_time c t,hardMap_restricted_iff r t⟩

end TTOrder
