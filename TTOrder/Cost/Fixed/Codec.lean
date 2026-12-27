module

public import TTOrder.Cost.Fixed.Codec.Reverse

/-! The image of the packing map on words of at least two letters.
Unused states of a boundary letter need not be recoverable, but the
canonical serialized train is recovered exactly. -/

@[expose] public section
namespace TTOrder.Fixed

variable {K : Type} [Field K] {c : Encoding.Code K} {D W : ℕ} [NeZero D] [NeZero W]

theorem pack_image (r : Encoding.Reader c) (s : Encoding.Bits) :
    (∃ u : List (Letter D W), 2 ≤ u.length ∧ pack c u = s) ↔
    ∃ X : Encoding.Input K, Encoding.Input.decode r s = some X ∧ 2 ≤ X.d ∧
      (∀ i, X.n i = D) ∧ X.train.Deterministic ∧
      ∀ j, X.train.bond j = if 0 < j ∧ j < X.d then W else 1 := by
  constructor
  · rintro ⟨u,hu,rfl⟩
    obtain ⟨X,hx,hm,hd,hb,e,he,_⟩ := decode_pack r u hu
    have hlen : X.d = u.length := by
      simpa only [List.length_map,List.length_finRange] using congrArg List.length he
    exact ⟨X,hx,hlen.symm ▸ hu,hm,hd,hb⟩
  · rintro ⟨X,hx,hl,hm,hd,hb⟩
    obtain ⟨u,hu,hp⟩ := pack_write c X hl hm hd hb
    exact ⟨u,hu.symm ▸ hl,hp.trans ((Encoding.Input.decode_iff r).mp hx).symm⟩

end TTOrder.Fixed
