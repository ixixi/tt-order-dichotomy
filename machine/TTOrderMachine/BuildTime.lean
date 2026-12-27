module

public import TTOrder.Cost.FlatBuild.Basic
public import TTOrderMachine.TraceTime.Guard
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership

/-! Polynomial-time assembly from point values and labelled minors.
The two neighbouring cuts are computed separately for each axis.
Each emitted entry uses its own right-hand side and a bounded solve. -/

@[expose] public section
namespace TTOrder.FlatBuild

open Cslib.Encoding Turing.MultiTapeTM ComputableInPolyTime Labelled

variable {K X : Type} [Field K] {d : X ↪ List Bool} {e : K ↪ List Bool}

theorem atPos_time {L : X → Label} {t i : X → ℕ}
    (hl : ComputableInPolyTime L d encLabel)
    (ht : ComputableInPolyTime t d encUnary) (hi : ComputableInPolyTime i d encUnary) :
    ComputableInPolyTime (fun p => atPos (L p) (t p) (i p)) d encUnary :=
  listGetDWithInput (listGetDWithInput hl hi []) ht 0

theorem cross_time {n t a : X → ℕ} {J : X → Path} {L : X → Label}
    (hn : ComputableInPolyTime n d encUnary) (hj : ComputableInPolyTime J d (encList encUnary))
    (hl : ComputableInPolyTime L d encLabel)
    (ht : ComputableInPolyTime t d encUnary) (ha : ComputableInPolyTime a d encUnary) :
    ComputableInPolyTime (fun p => cross (n p) (J p) (L p) (t p) (a p)) d (encList encUnary) := by
  have hp := fst d encUnary
  have hi := snd d encUnary
  have h := ite' (decide_mem (hj.comp hp) hi) (ht.comp hp) (ha.comp hp)
  exact mapWithInput (f := fun p i => atPos (L p) (if decide (i ∈ J p) then t p else a p) i)
    (range.comp hn) (atPos_time (hl.comp hp) h hi)

theorem joinAt_time {n i x t a : X → ℕ} {J : X → Path} {L R : X → Label}
    (hn : ComputableInPolyTime n d encUnary) (hj : ComputableInPolyTime J d (encList encUnary))
    (hi : ComputableInPolyTime i d encUnary)
    (hl : ComputableInPolyTime L d encLabel) (hr : ComputableInPolyTime R d encLabel)
    (hx : ComputableInPolyTime x d encUnary)
    (ht : ComputableInPolyTime t d encUnary) (ha : ComputableInPolyTime a d encUnary) :
    ComputableInPolyTime (fun p => joinAt (n p) (J p) (i p) (L p) (R p) (x p) (t p) (a p))
      d (encList encUnary) := by
  have hp := fst d encUnary
  have hk := snd d encUnary
  have h₁ := atPos_time (hl.comp hp) (ht.comp hp) hk
  have h₂ := atPos_time (hr.comp hp) (ha.comp hp) hk
  exact mapWithInput (f := fun p k => if decide (k ∈ J p) then atPos (L p) (t p) k
    else if decide (k = i p) then x p else atPos (R p) (a p) k) (range.comp hn)
    (ite' (decide_mem (hj.comp hp) hk) h₁ (ite' (decide_eq' hk (hi.comp hp)) (hx.comp hp) h₂))

variable {eval : X → Value K} {find : X → Finder}

omit [Field K] in
theorem table_time {n : X → ℕ} {J : X → Path} {R : X → Mark}
    (he : ComputableInPolyTime (fun p : X × Path => eval p.1 p.2) (encProd d (encList encUnary)) e)
    (hn : ComputableInPolyTime n d encUnary) (hj : ComputableInPolyTime J d (encList encUnary))
    (hr : ComputableInPolyTime R d (encProd encUnary encLabel)) :
    ComputableInPolyTime (fun p => table (eval p) (n p) (J p) (R p)) d (encList (encList e)) := by
  have hu := range.comp (fst' hr)
  have hp := fst d encUnary
  have hq := fst (encProd d encUnary) encUnary
  have ht := snd (encProd d encUnary) encUnary
  have hx := hp.comp hq
  have hc := cross_time (hn.comp hx) (hj.comp hx) ((snd' hr).comp hx) ht (snd' hq)
  let f (p : X) (a t : ℕ) := eval p (cross (n p) (J p) (R p).2 t a)
  exact mapWithInput (f := fun p a => (List.range (R p).1).map (f p a)) hu
    (mapWithInput (f := fun q : X × ℕ => f q.1 q.2) (hu.comp hp) (he.comp (hx.prod hc)))

variable (b : ℕ)
  (hs : ComputableInPolyTime (fun p : ℕ × List (List K) × List K × ℕ =>
    FlatSolve.solve b p.1 p.2.1 p.2.2.1 p.2.2.2)
    (encProd encUnary (encProd (encList (encList e)) (encProd (encList e) encUnary))) e)

include hs in
theorem component_time {n i x t k : X → ℕ} {J : X → Path} {L R : X → Mark} {last : X → Bool}
    (he : ComputableInPolyTime (fun p : X × Path => eval p.1 p.2) (encProd d (encList encUnary)) e)
    (hn : ComputableInPolyTime n d encUnary) (hj : ComputableInPolyTime J d (encList encUnary))
    (hi : ComputableInPolyTime i d encUnary)
    (hl : ComputableInPolyTime L d (encProd encUnary encLabel))
    (hr : ComputableInPolyTime R d (encProd encUnary encLabel))
    (hend : ComputableInPolyTime last d encBool)
    (hx : ComputableInPolyTime x d encUnary) (ht : ComputableInPolyTime t d encUnary)
    (hk : ComputableInPolyTime k d encUnary) :
    ComputableInPolyTime (fun p => component (eval p) b (n p) (J p) (i p) (L p) (R p)
      (last p) (x p) (t p) (k p)) d e := by
  have hp := fst d encUnary
  have ha := snd d encUnary
  have hjoin := joinAt_time (hn.comp hp) (hj.comp hp) (hi.comp hp)
    ((snd' hl).comp hp) ((snd' hr).comp hp) (hx.comp hp) (ht.comp hp) ha
  let rhs (p : X) (a : ℕ) := eval p (joinAt (n p) (J p) (i p) (L p).2 (R p).2 (x p) (t p) a)
  have hv := he.comp (hp.prod hjoin)
  have hm := table_time (eval := eval) he hn ((cons encUnary).comp (hi.prod hj)) hr
  have hy := mapWithInput (f := rhs) (range.comp (fst' hr)) hv
  exact ite' hend (hv.comp (id'.prod (const 0))) (hs.comp ((fst' hr).prod (hm.prod (hy.prod hk))))

omit [Field K] in
theorem make_time {m u w : X → ℕ} {f : X → ℕ → ℕ → ℕ → K}
    (hm : ComputableInPolyTime m d encUnary) (hu : ComputableInPolyTime u d encUnary)
    (hw : ComputableInPolyTime w d encUnary)
    (hf : ∀ {x t k : X × ℕ → ℕ},
      ComputableInPolyTime x (encProd d encUnary) encUnary →
      ComputableInPolyTime t (encProd d encUnary) encUnary →
      ComputableInPolyTime k (encProd d encUnary) encUnary →
      ComputableInPolyTime (fun p : X × ℕ => f p.1 (x p) (t p) (k p)) (encProd d encUnary) e) :
    ComputableInPolyTime (fun p => make (m p) (u p) (w p) (f p)) d (Flat.encBlock e) := by
  have hp := fst d encUnary
  have hi := snd d encUnary
  have hq := unary_div' hi (hw.comp hp)
  have hv := hf (unary_div' hq (hu.comp hp)) (unary_mod' hq (hu.comp hp)) (unary_mod' hi (hw.comp hp))
  have h := mapWithInput (f := fun p i => f p (i/w p/u p) (i/w p%u p) (i%w p))
    (range.comp (unary_mul' (unary_mul' hm hu) hw)) hv
  exact hm.prod (hu.prod (hw.prod h))

private theorem lift_time {Y : Type} {y : Y ↪ List Bool} {f : X → Path → Y}
    (hf : ComputableInPolyTime (fun p : X × Path => f p.1 p.2) (encProd d (encList encUnary)) y) :
    ComputableInPolyTime (fun p : (X × ℕ) × Path => f p.1.1 p.2)
      (encProd (encProd d encUnary) (encList encUnary)) y :=
  hf.comp ((fst' (fst' id')).prod (snd' id'))

include hs in
theorem core_time {dims v : X → Path} {zero : X → Bool} {s : X → ℕ}
    (he : ComputableInPolyTime (fun p : X × Path => eval p.1 p.2) (encProd d (encList encUnary)) e)
    (hf : ComputableInPolyTime (fun p : X × Path => find p.1 p.2)
      (encProd d (encList encUnary)) (encProd encUnary encLabel))
    (hd : ComputableInPolyTime dims d (encList encUnary))
    (hv : ComputableInPolyTime v d (encList encUnary))
    (hz : ComputableInPolyTime zero d encBool)
    (ht : ComputableInPolyTime s d encUnary) :
    ComputableInPolyTime (fun p => core (eval p) (find p) b (dims p) (v p) (zero p) (s p))
      d (Flat.encBlock e) := by
  have hi := listGetDWithInput hv ht 0
  have hm := listGetDWithInput hd hi 0
  have hj := listTakeWithInput hv ht
  have hend := decide_eq' (unary_succ.comp ht) ((length_list _).comp hv)
  have hfirst := decide_eq' ht (const 0)
  have hl := ite' hfirst (const (1,[])) (hf.comp (id'.prod hj))
  have hnext := (listAppend encUnary).comp (hj.prod ((cons encUnary).comp (hi.prod (const []))))
  have hr := ite' hend (const (1,[])) (hf.comp (id'.prod hnext))
  have hzero := make_time (e := e) (f := fun _ _ _ _ => 0) hm (const 1) (const 1)
    (fun _ _ _ => const 0)
  have hp := fst d encUnary
  have hn := ((length_list _).comp hd).comp hp
  let F (p : X) := component (eval p) b (dims p).length ((v p).take (s p)) ((v p).getD (s p) 0)
    (if decide (s p = 0) then (1,[]) else find p ((v p).take (s p)))
    (if decide (s p+1 = (v p).length) then (1,[]) else find p ((v p).take (s p) ++ [(v p).getD (s p) 0]))
    (decide (s p+1 = (v p).length))
  have hcore := make_time (e := e) (f := F) hm (fst' hl) (fst' hr) (by
    intro x t k hx ht hk
    exact component_time (eval := fun p : X × ℕ => eval p.1) b hs (lift_time (f := eval) he)
      hn (hj.comp hp) (hi.comp hp) (hl.comp hp) (hr.comp hp) (hend.comp hp) hx ht hk)
  exact ite' hz hzero hcore

include hs in
theorem run_time {dims v : X → Path}
    (he : ComputableInPolyTime (fun p : X × Path => eval p.1 p.2) (encProd d (encList encUnary)) e)
    (hf : ComputableInPolyTime (fun p : X × Path => find p.1 p.2)
      (encProd d (encList encUnary)) (encProd encUnary encLabel))
    (hd : ComputableInPolyTime dims d (encList encUnary))
    (hv : ComputableInPolyTime v d (encList encUnary)) :
    ComputableInPolyTime (fun p => run (eval p) (find p) b (dims p) (v p)) d (Flat.encData e) := by
  have hp := fst d encUnary
  have hz := decide_eq' (fst' (hf.comp (hp.prod (const [])))) (const 0)
  have hc := core_time (eval := fun p : X × ℕ => eval p.1) (find := fun p : X × ℕ => find p.1)
    b hs (lift_time (f := eval) he) (lift_time (f := find) hf)
    (hd.comp hp) (hv.comp hp) hz (snd d encUnary)
  exact mapWithInput (f := fun p => core (eval p) (find p) b (dims p) (v p) (decide ((find p []).1 = 0)))
    (range.comp ((length_list _).comp hv)) hc

end TTOrder.FlatBuild
