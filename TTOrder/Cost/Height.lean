module

public import TTOrder.Cost.Height.Output
public import TTOrder.Cost.Height.Reconstruct

/-! Exact output sizes for the encoded problem, in every proposed
order and at every threshold. The column labels of the recovered TT
are its input positions. The external permutation identifies these
positions with the original axes. These are length bounds only. -/

@[expose] public section
namespace TTOrder.Height

open Encoding
variable {K : Type} [Field K] {c : Code K} {s : Bits} {b B : ℕ}

theorem Short.fits {X : Input K} {r : Reader c} {v : List (Fin X.d)}
    (h : Short r X v b B) : Fits X.eval b v := by
  obtain ⟨C,he,hb,_,_,Y,f,_,hv,_⟩ := h
  have hn : v.Nodup := hv ▸ (List.nodup_finRange Y.d).map f.injective
  have hs : v.toFinset = Finset.univ := by
    rw [← hv]
    ext i
    obtain ⟨j,rfl⟩ := f.surjective i
    exact iff_of_true (List.mem_toFinset.mpr
      (List.mem_map.mpr ⟨j,List.mem_finRange _,rfl⟩)) (Finset.mem_univ _)
  refine ⟨hn,hs,fun t _ ht => ?_⟩
  rw [← he]
  exact (C.cutRank_le_bond hn t).trans (hb _ ht.le).2

/-- Over the rationals, the code of a train simultaneously minimizing
all positive bond dimensions takes at most quadratically many bits in
the original file length for each fixed threshold. -/
theorem rational_output {X : Input ℚ} (h : Input.decode ratReader s = some X)
    (hb : 1 ≤ b) (v : List (Fin X.d)) :
    Fits X.eval b v ↔ Short ratReader X v b (outputBits s.length b (coreBits s.length b)) := by
  refine ⟨fun hf => ?_,Short.fits⟩
  obtain ⟨hd,hD,hT⟩ := input_tensor h
  obtain ⟨C,he,hb',ht,hc⟩ := short_train hb hd hD hT (order_ne_nil hf) hf
  exact short_of_sizes _ h hf C he hb' ht hc

/-- Over a fixed finite field the corresponding bound is linear. -/
theorem finite_output_iff [DecidableEq K] (l : List K) (hl : ∀ x, x ∈ l)
    {X : Input K} (h : Input.decode (fixedReader l hl) s = some X)
    (hb : 1 ≤ b) (v : List (Fin X.d)) :
    Fits X.eval b v ↔ Short (fixedReader l hl) X v b (outputBits s.length b l.length) :=
  ⟨finite_output l hl h hb,Short.fits⟩

end TTOrder.Height
