module

public import TTOrderMachine.FlatSelect
public import TTOrderMachine.FlatChannels
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain

/-! Reuse one pivot on all requests of the selector. -/

@[expose] public section
namespace TTOrder.FlatSelect

open Queue (Word Batch)
open Cslib.Encoding Turing.MultiTapeTM ComputableInPolyTime

variable {K L F X : Type} [Field K] [Field L] [Field F] {c : Encoding.Code K}
  {r : Encoding.Reader c} {φ : K →+* L} {ψ : L →+* F}
  {e : L ↪ List Bool} {d : X ↪ List Bool}
  {E : FlatPivot.Extractor r φ ψ e} {s : X → Encoding.Bits}
  {l t : X → Word} {z : X → FlatPivot.Raw L} {j : ℕ}

theorem provider_fast (A : FlatChannels.Provider E) (j : ℕ)
    (hs : ComputableInPolyTime s d encBits) (hl : ComputableInPolyTime l d word)
    (ht : ComputableInPolyTime t d word) (hz : ComputableInPolyTime z d (FlatPivot.encRaw e)) :
    Fast d (fun p b => A.pull j (s p,l p,t p,b,z p)) e := by
  have hp := fst d word
  have hb := snd d word
  exact (A.time j).comp ((hs.comp hp).prod ((hl.comp hp).prod
    ((ht.comp hp).prod (hb.prod (hz.comp hp)))))

theorem provider_run_time [DecidableEq L] (A : FlatChannels.Provider E)
    (op : FlatAlgebra.Fast j e)
    (hs : ComputableInPolyTime s d encBits) (hl : ComputableInPolyTime l d word)
    (ht : ComputableInPolyTime t d word) {B : X → Batch} (hB : ComputableInPolyTime B d batch) :
    ComputableInPolyTime (fun p =>
      run (fun b => A.pull j (s p,l p,t p,b,E.find j (s p,l p,t p))) (B p)) d (encOutput j e) := by
  have hz := (E.time j).comp (hs.prod (hl.prod ht))
  exact run_time op (provider_fast A j hs hl ht hz) hB

end TTOrder.FlatSelect
