module

public import TTOrderMachine.Resolve.Code
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat

/-! A large family requires a bounded matrix order, yet may contain
arbitrarily many candidate blocks. The selector, the row computation
and both instruction projections are compiled separately. -/

@[expose] public section
namespace TTOrder.Resolve
open Queue Encoding Cslib.Encoding Turing.MultiTapeTM ComputableInPolyTime

variable {X : Type} {d : X ↪ Encoding.Bits} {M : X → Store} {b S : X → Word} {U : X → Batch}

theorem cached_time (hm : ComputableInPolyTime M d encStore)
    (hb : ComputableInPolyTime b d encWord) :
    ComputableInPolyTime (fun x => (Queue.read (M x) (b x)).2.2) d encBatch := by
  have hp := fst d (encProd encWord encSlot)
  have ht := snd d (encProd encWord encSlot)
  have hf := filterWithInput (test := fun x (p : Word × Slot) => decide (p.1 = b x))
    hm (decide_eq' ht.fst' (hb.comp hp))
  exact (listGetDWithInput hf (const 0) default).snd'.snd'.snd'

structure Immediate (d : X ↪ Encoding.Bits) (a : X → Instruction) : Prop where
  goals : ComputableInPolyTime (fun x => (a x).next) d encBatch
  paths : ∀ {w : X → Word}, ComputableInPolyTime w d encWord →
    ComputableInPolyTime (fun x => (a x).lift (w x)) d encBatch

theorem Immediate.branch {f : X → Bool} {a c : X → Instruction}
    (hf : ComputableInPolyTime f d encBool) (ha : Immediate d a) (hc : Immediate d c) :
    Immediate d (fun x => if f x then a x else c x) := by
  constructor
  · exact (ite' hf ha.goals hc.goals).of_enc_eq (fun x => by split <;> rfl)
  · intro w hw
    exact (ite' hf (ha.paths hw) (hc.paths hw)).of_enc_eq (fun x => by split <;> rfl)

theorem Immediate.stop : Immediate d (fun _ => halt) :=
  ⟨const [],fun _ => const []⟩

theorem Immediate.restore {a : X → Word → Row}
    (hs : ComputableInPolyTime S d encWord) (hu : ComputableInPolyTime U d encBatch)
    (ha : RowFast d a) :
    Immediate d (fun x => Queue.restore (S x) (U x) (a x)) := by
  have hz := ha.best_time hu
  exact ⟨(cons encWord).comp ((minus_time hs hz).prod (const [])),
    fun hw => ha.fill_time hu hz hw⟩

namespace Kit

variable {K L F : Type} [Field K] [Field L] [DecidableEq L] [Field F] {c : Code K}
  {r : Reader c} {φ : K →+* L} {ψ : L →+* F} {e : L ↪ Encoding.Bits}
  {s : X → Encoding.Bits} {l t : X → Word} {n : X → ℕ} {j : ℕ}
  {xs : X → List (Prepare.Mat L j)} (k : Kit r φ ψ e)

theorem solve_time (j : ℕ) {O : X → FlatAux.Output L}
    (hs : ComputableInPolyTime s d encBits) (hl : ComputableInPolyTime l d encWord)
    (ht : ComputableInPolyTime t d encWord)
    (ho : ComputableInPolyTime O d (FlatAux.encOutput e))
    (hb : ComputableInPolyTime b d encWord) :
    ComputableInPolyTime (fun x => k.solve j (s x) (l x) (t x) (O x) (b x)) d encBatch := by
  have hz := (k.ext.time j).comp (hs.prod (hl.prod ht))
  exact FlatAux.solve_time j k.arith.toOperations k.timed (k.fast.comp hs) hl ht hb hz ho

theorem two_time (hs : ComputableInPolyTime s d encBits)
    (hl : ComputableInPolyTime l d encWord) (ht : ComputableInPolyTime t d encWord)
    (hm : ComputableInPolyTime M d encStore) (hx : ComputableInPolyTime xs d (FlatAlgebra.enc j e))
    (hb : ComputableInPolyTime b d encWord) :
    ComputableInPolyTime (fun x =>
      two (M x) ((Characters.records k.roots (xs x)).map (FlatChars.coeffs (xs x)))
        (fun cs => k.solve j (s x) (l x) (t x)
          (FlatRealize.plus2 j (k.anchor.get j (s x,l x,t x)) (xs x) cs)) (b x)) d encRow := by
  have hp := fst d (encList e)
  have hc := snd d (encList e)
  have ha := (k.anchor.time j).comp (hs.prod (hl.prod ht))
  have ho := FlatRealize.plus2_time k.arith (ha.comp hp) (hx.comp hp) hc
  have hsol := k.solve_time j (hs.comp hp) (hl.comp hp) (ht.comp hp) ho (hb.comp hp)
  have hs' := (FlatChars.coeffs_time k.arith k.rootsTime j).comp hx
  have hz := mapWithInput (f := fun x cs => k.solve j (s x) (l x) (t x)
    (FlatRealize.plus2 j (k.anchor.get j (s x,l x,t x)) (xs x) cs) (b x)) hs' hsol
  exact (cons encBatch).comp ((cached_time hm hb).prod hz)

theorem three_time (hs : ComputableInPolyTime s d encBits)
    (hl : ComputableInPolyTime l d encWord) (ht : ComputableInPolyTime t d encWord)
    (hx : ComputableInPolyTime xs d (FlatAlgebra.enc j e))
    (hb : ComputableInPolyTime b d encWord) :
    ComputableInPolyTime (fun x =>
      three (k.solve j (s x) (l x) (t x)
        (FlatRealize.regular3 j (k.anchor.get j (s x,l x,t x)) (xs x))) (b x)) d encRow := by
  have ha := (k.anchor.time j).comp (hs.prod (hl.prod ht))
  have hz := k.solve_time j hs hl ht (FlatRealize.regular3_time k.arith ha hx) hb
  exact (cons encBatch).comp (hz.prod ((cons encBatch).comp (hz.prod (const []))))

theorem rows_time (hs : ComputableInPolyTime s d encBits)
    (hl : ComputableInPolyTime l d encWord) (ht : ComputableInPolyTime t d encWord)
    (hm : ComputableInPolyTime M d encStore) (hx : ComputableInPolyTime xs d (FlatAlgebra.enc j e))
    (hn : ComputableInPolyTime n d encUnary) :
    RowFast d (fun x => k.rows j (s x) (l x) (t x) (M x) (xs x) (n x)) := by
  have hp := fst d encWord
  have hb := snd d encWord
  have h₂ := k.two_time (hs.comp hp) (hl.comp hp) (ht.comp hp) (hm.comp hp) (hx.comp hp) hb
  have h₃ := k.three_time (hs.comp hp) (hl.comp hp) (ht.comp hp) (hx.comp hp) hb
  unfold RowFast
  apply (ite' (decide_eq' (hn.comp hp) (const 2)) h₂ h₃).of_enc_eq
  intro x
  simp only [rows,Function.comp_apply]
  split <;> rfl

theorem process_time (j : ℕ) (hs : ComputableInPolyTime s d encBits)
    (hl : ComputableInPolyTime l d encWord) (ht : ComputableInPolyTime t d encWord)
    (hm : ComputableInPolyTime M d encStore) (hS : ComputableInPolyTime S d encWord)
    (hu : ComputableInPolyTime U d encBatch) :
    Immediate d (fun x => k.process j (s x) (l x) (t x) (M x) (S x) (U x)) := by
  have hz := FlatSelect.provider_run_time k.provider (k.alg j) hs hl ht hu
  have ha := k.rows_time hs hl ht hm hz.snd'.fst' hz.snd'.snd'
  exact Immediate.branch (unary_le' (const 4) hz.snd'.snd') Immediate.stop
    (Immediate.restore hS hz.fst' ha)

theorem dispatch (hs : ComputableInPolyTime s d encBits)
    (hm : ComputableInPolyTime M d encStore) (hS : ComputableInPolyTime S d encWord)
    (hu : ComputableInPolyTime U d encBatch) (hn : ComputableInPolyTime n d encUnary) :
    Immediate d (fun x => k.heavy (s x) (M x) (S x) (U x) (n x)) := by
  have hl := minus_time hS ((ComputableInPolyTime.flatten encUnary).comp hu)
  have ht := FlatBook.neg_time (range.comp ((length (Flat.encBlock e)).comp (k.fast.comp hs))) hS
  have h (j : ℕ) := k.process_time j hs hl ht hm hS hu
  exact Immediate.branch (decide_eq' hn (const 1)) (h 1)
    (Immediate.branch (decide_eq' hn (const 2)) (h 2)
      (Immediate.branch (decide_eq' hn (const 3)) (h 3)
        (Immediate.branch (decide_eq' hn (const 4)) (h 4) (h 0))))

theorem time : HeavyTime encBits k.heavy := by
  have hh {Y : Type} {a : Y ↪ Encoding.Bits} {f : Y → Request Encoding.Bits}
      (hf : ComputableInPolyTime f a (encRequest encBits)) :=
    k.dispatch hf.fst' hf.snd'.fst' hf.snd'.snd'.fst'
      hf.snd'.snd'.snd'.fst' hf.snd'.snd'.snd'.snd'
  exact ⟨(hh id').goals,(hh (fst _ encWord)).paths (snd _ _)⟩

end Kit
end TTOrder.Resolve
