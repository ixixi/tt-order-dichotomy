module

public import TTOrder.Cost.FlatAux.Rank
public import TTOrderMachine.ScanTime
public import TTOrderMachine.Flat.Rational
public import TTOrderMachine.FlatHigh

/-! Remeasure the raw train before each cut sweep. In particular the
bound for rational entries includes the output matrices supplied by the
algebra calculation, independently of how they were obtained. -/

@[expose] public section
namespace TTOrder.FlatAux
open Auxiliary Product Encoding Local Cslib.Encoding Turing.MultiTapeTM ComputableInPolyTime
open RawBasis

variable {K X : Type} [Field K] {e : K ↪ List Bool} {d : X ↪ List Bool}

def Ranker.Timed (e : K ↪ List Bool) (a : Ranker K) :=
  ComputableInPolyTime (fun p : Flat.Data K × Queue.Word => a.ask p.1 p.2)
    (encProd (Flat.encData e) FlatBook.wordCode) encUnary

theorem capped_time {f : X → ℕ → Bool}
    (hf : ∀ b, ComputableInPolyTime (fun x => f x b) d encBool) :
    ComputableInPolyTime (fun x => capped (f x)) d encUnary :=
  ite' (hf 0) (const 0) (ite' (hf 1) (const 1) (ite' (hf 2) (const 2)
    (ite' (hf 3) (const 3) (ite' (hf 4) (const 4) (const 5)))))

omit [Field K] in
theorem apply_time {f : ℕ → ℕ × Flat.Data K × Queue.Word → Bool}
    {w : Flat.Data K → List Bool} (hw : ComputableInPolyTime w (Flat.encData e) encBits)
    (hf : ∀ b, ComputableInPolyTime (f b)
      (encProd encUnary (encProd (Flat.encData e) FlatBook.wordCode)) encBool) :
    ComputableInPolyTime (fun p : Flat.Data K × Queue.Word =>
      capped fun b => f b ((w p.1).length,p)) (encProd (Flat.encData e) FlatBook.wordCode)
      encUnary := by
  have hn := length_bits.comp (hw.comp (fst _ FlatBook.wordCode))
  have h (b : ℕ) := (hf b).comp (hn.prod id')
  exact capped_time (f := fun (p : Flat.Data K × Queue.Word) b => f b ((w p.1).length,p)) h

noncomputable def rational : Ranker ℚ where
  ask u s :=
    let N := (Flat.write rationals u).length
    capped fun b => passes (b+1) (clip encRat (b+1) (bits (b+1) N) N) u s
  correct := by
    intro d W n C hc S
    have hw := bounds rationals C hc
    have hh : Height.payload (coefficients C) ≤ (Flat.write rationals (Flat.data C)).length := by
      rw [Flat.write_data,encode,List.length_append]
      exact Nat.le_add_left _ _
    apply capped_eq
    intro b
    exact FlatAux.passes_iff C S b (throughout_rational _ _ hh (fun t ht => (hw t ht).2))
      hw (fun _ ha hv hz => rational_clip ha hv hz)

theorem rational_time : Ranker.Timed encRat rational := by
  exact apply_time (f := fun b p =>
    passes (b+1) (clip encRat (b+1) (bits (b+1) p.1) p.1) p.2.1 p.2.2)
    Flat.rational_write_time (fun b => rational_passes_time (b+1))

variable [Fintype K] [DecidableEq K]

noncomputable def finite (c : Code K) : Ranker K where
  ask u s :=
    let N := (Flat.write c u).length
    capped fun b => passes (b+1) (clip (encFinite K) (b+1) (Nat.card K) N) u s
  correct := by
    intro d W n C hc S
    have hw := bounds c C hc
    apply capped_eq
    intro b
    exact FlatAux.passes_iff C S b (throughout_trivial _ _ (fun _ => True) (fun _ => trivial))
      hw (fun _ ha hv _ => finite_clip ha hv)

theorem finite_time (c : Code K) : Ranker.Timed (encFinite K) (finite c) := by
  exact apply_time (f := fun b p =>
    passes (b+1) (clip (encFinite K) (b+1) (Nat.card K) p.1) p.2.1 p.2.2)
    (Flat.finite_write_time c) (fun b => finite_passes_time K (b+1))

end TTOrder.FlatAux
