module

public import TTOrderMachine.FlatFactor.Spec
public import TTOrderMachine.FlatFactor.Time
public import TTOrderMachine.Reconstruct
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain

/-! Reduction of component search to connected instances. The search
routine receives a canonical string over the original coefficient field.
Only the correctness proof extends scalars. -/

@[expose] public section
namespace TTOrder.FlatFactor

open Encoding Cslib.Encoding Turing.MultiTapeTM ComputableInPolyTime
open FlatBuild Grouping

variable {K L : Type} [Field K] [Field L] [Infinite L] {c : Code K} {r : Reader c}
  {φ : K →+* L} {e : K ↪ Encoding.Bits} {b : ℕ} {q : ℕ → ℕ}

theorem names_eq {d : ℕ} (C : Finset (Fin d)) : (names C).map Fin.val = axes C := by
  rw [names,axes,← Fixed.range_pos,List.filter_map]
  congr 2
  funext i
  simp [Fin.val_injective.eq_iff]

theorem restore_time {X : Type} {d : X ↪ Encoding.Bits} {J w : X → List ℕ}
    (hj : ComputableInPolyTime J d (encList encUnary))
    (hw : ComputableInPolyTime w d (encList encUnary)) :
    ComputableInPolyTime (fun p => restore (J p) (w p)) d (encList encUnary) :=
  mapWithInput (f := fun p i => (J p).getD i 0) hw
    (listGetDWithInput (hj.comp (fst d encUnary)) (snd d encUnary) 0)

variable [DecidableEq K]

noncomputable def contract (B : Builder r 1 e) (q : ℕ → ℕ) (p : Pair) : Encoding.Bits :=
  let u := Parsing.candidate B.letter p.1
  let N := p.1.length
  Flat.write c (run (fits e (q N) N) u (point (B.find N u)) p.2)

theorem contract_time (B : Builder r 1 e) (op : Local.Operations e)
    (hq : ComputableInPolyTime q encUnary encUnary) :
    ComputableInPolyTime (contract B q) encPair encBits := by
  have hs := fst encBits (encList encUnary)
  have hj := snd encBits (encList encUnary)
  have hn := length_bits.comp hs
  have hu := (Parsing.candidate_time B.fast).comp hs
  have hl := snd' (B.search_time.comp (hn.prod (hu.prod (const []))))
  have hx := mapWithInput (f := fun _ z => z.getD 0 0) hl
    (listGetDWithInput (snd' id') (const 0) 0)
  exact (Flat.write_time e c B.fast.put).comp (run_time op hq hn hu hx hj)

theorem contract_spec (B : Builder r 1 e) {s : Encoding.Bits} {X : Input K}
    (hx : Input.decode r s = some X) {P : List K → K → Prop} (hp : Closed P)
    (hg : Safe (fits e (q s.length) s.length) P (coefficients X.train) s.length)
    (ht : (fun x => φ (X.eval x)) ≠ 0) {C : Finset (Fin X.d)}
    (hc : C ∈ components (fun x => φ (X.eval x))) :
    ConnectedInstance r φ (fun x => φ (X.eval x)) C (contract B q (s,axes C)) := by
  have h : X.eval ≠ 0 := by
    intro hz
    apply ht
    funext x
    simp [hz]
  obtain ⟨a,ha,he⟩ := point_spec (B.finds hx) h
  simp only [contract,(RawBasis.decoded B.toTest hx).2,he]
  exact (run_spec r hx a (component_nonempty hc) mem_axes hp hg).connected φ ha hc

theorem transfer (B : Builder r 1 e) (op : Local.Operations e)
    (hq : ComputableInPolyTime q encUnary encUnary)
    {P : List K → K → Prop} (hp : Closed P)
    (hg : ∀ {s : Encoding.Bits} {X : Input K}, Input.decode r s = some X →
      Safe (fits e (q s.length) s.length) P (coefficients X.train) s.length)
    (h : ConnectedSearch r φ b) (hb : 1 ≤ b) : LocalSearch r φ b := by
  obtain ⟨g,hg',hs⟩ := h
  refine ⟨fun p => restore p.2 (g (contract B q p)),
    restore_time (snd encBits (encList encUnary)) (hg'.comp (contract_time B op hq)),?_⟩
  intro s X hx
  dsimp only
  intro ht C hc hr
  obtain ⟨Y,hy,hn,hc',hw⟩ := contract_spec B hx hp (hg hx) ht hc
  obtain ⟨w,hf,he⟩ := hs hy hn hc' ((hw b hb).1.mpr hr)
  obtain ⟨v,hv,hv'⟩ := (hw b hb).2 w hf
  rw [names_eq,he] at hv'
  exact ⟨v,hv,hv'⟩

end TTOrder.FlatFactor

namespace TTOrder.Grouping.ConnectedSearch

open Encoding Cslib.Encoding Turing.MultiTapeTM ComputableInPolyTime
open FlatBuild FlatFactor

variable {K L : Type} [Field K] [Field L] [Infinite L] {c : Code K} {b : ℕ}

theorem rational {φ : ℚ →+* L} (h : ConnectedSearch ratReader φ b) (hb : 1 ≤ b) :
    LocalSearch ratReader φ b :=
  transfer (builderQ 1) Local.rational_operations (q := fun N => 6*N+11)
    (unary_add' (unary_mul' (const 6) id') (const 11)) short_closed rational_safe h hb

theorem finite [Fintype K] [DecidableEq K] {r : Reader c} {φ : K →+* L}
    (h : ConnectedSearch r φ b) (hb : 1 ≤ b) : LocalSearch r φ b :=
  transfer (builderF r 1) (Local.finite_operations K) (q := fun _ => Nat.card K)
    (const _) (closed_trivial K) (fun _ => finite_safe _ _) h hb

end TTOrder.Grouping.ConnectedSearch
