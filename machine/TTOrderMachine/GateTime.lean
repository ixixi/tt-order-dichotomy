module

public import TTOrderMachine.AssembleTime
public import TTOrderMachine.FlatGrow
public import TTOrder.Cost.Queue.Strategy

/-! Compilation of the rank-only part of a row. Computations of the
child list and of proposed lifts use the same deterministic instruction. -/

@[expose] public section
namespace TTOrder.Queue

open Cslib.Encoding Turing.MultiTapeTM ComputableInPolyTime

variable {X A : Type} {e : X ↪ List Bool} {c : A ↪ List Bool}
  {g J S w : X → Word} {r : X → FlatBook.Ask} {i : X → ℕ}

theorem eligible_time (h : FlatBook.Fast e g r)
    (hs : ComputableInPolyTime S e encWord) (hi : ComputableInPolyTime i e encUnary) :
    ComputableInPolyTime (fun x => eligible (g x) (r x) (S x) (i x)) e encBool := by
  have hu := minus_time hs (FlatBook.one_time hi)
  have hc := h.cut_time hu
  have hh := h.test_time hu (FlatBook.neg_time h.axes hs)
  exact bool_and' (unary_le' hc (const 4)) (decide_eq' hc hh)

theorem lasts_time (h : FlatBook.Fast e g r) (hj : ComputableInPolyTime J e encWord)
    (hs : ComputableInPolyTime S e encWord) :
    ComputableInPolyTime (fun x => lasts (g x) (r x) (J x) (S x)) e encWord := by
  have hp := fst e encUnary
  exact filterWithInput (test := fun x => eligible (g x) (r x) (S x)) (minus_time hs hj)
    (eligible_time (h.pull hp) (hs.comp hp) (snd _ _))

theorem gate_time (h : FlatBook.Fast e g r) (hj : ComputableInPolyTime J e encWord)
    (hs : ComputableInPolyTime S e encWord) {cont : X → Instruction}
    {f : X → Instruction → Batch}
    (hc : ComputableInPolyTime (fun x => f x (cont x)) e encBatch)
    (hz : ∀ x, f x halt = [])
    (ha : ∀ j : X → ℕ, ComputableInPolyTime j e encUnary →
      ComputableInPolyTime (fun x => f x (appendOne (S x) (j x))) e encBatch) :
    ComputableInPolyTime (fun x => f x (gate (g x) (r x) (J x) (S x) (cont x)))
      e encBatch := by
  have hb := bool_or' (decide_eq' hs hj) (bool_not.comp (unary_le' (h.cut_time hs) (const 4)))
  have hl := lasts_time h hj hs
  have ht := ha _ (listGetDWithInput hl (const 0) 0)
  have hh := ite' hb (const []) (ite' (decide_eq' hl (const [])) hc ht)
  exact hh.of_enc_eq fun x => by
    apply congrArg encBatch
    dsimp only [gate,allowed,Function.comp_apply]
    split <;> rename_i hc'
    · simp only [hc',ite_true,hz]
    · simp only [hc']
      split
      · contradiction
      · split <;> rfl

theorem branch_next (hj : ComputableInPolyTime J e encWord) (hs : ComputableInPolyTime S e encWord) :
    ComputableInPolyTime (fun x => (branchAll (J x) (S x)).next) e encBatch :=
  mapWithInput (f := fun x => dropOne (S x)) (minus_time hs hj)
    (minus_time (hs.comp (fst _ _)) (FlatBook.one_time (snd _ _)))

theorem branch_lift (hj : ComputableInPolyTime J e encWord) (hs : ComputableInPolyTime S e encWord)
    (hw : ComputableInPolyTime w e encWord) :
    ComputableInPolyTime (fun x => (branchAll (J x) (S x)).lift (w x)) e encBatch :=
  mapWithInput (f := fun x i => w x ++ [i]) (minus_time hs hj)
    ((listAppend encUnary).comp ((hw.comp (fst _ _)).prod (FlatBook.one_time (snd _ _))))

abbrev Request (X : Type) := X × Store × Word × Batch × ℕ
abbrev encRequest (e : X ↪ List Bool) :=
  encProd e (encProd encStore (encProd encWord (encProd encBatch encUnary)))

def issue (a : X → Heavy) (p : Request X) :=
  a p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2

structure HeavyTime (e : X ↪ List Bool) (a : X → Heavy) : Prop where
  next : ComputableInPolyTime (fun p => (issue a p).next) (encRequest e) encBatch
  lift : ComputableInPolyTime (fun p : Request X × Word => (issue a p.1).lift p.2)
    (encProd (encRequest e) encWord) encBatch

variable {a : X → Heavy}

theorem strategy_time (h : FlatBook.Fast e g r) {m : X → Store} {H : X → Word} {k : X → ℕ}
    (_hm : ComputableInPolyTime m e encStore) (hj : ComputableInPolyTime J e encWord)
    (hh : ComputableInPolyTime H e encWord) (hs : ComputableInPolyTime S e encWord)
    (hk : ComputableInPolyTime k e encUnary) {f : X → Instruction → Batch}
    (hb : ComputableInPolyTime (fun x => f x (branchAll (J x) (S x))) e encBatch)
    (hz : ∀ x, f x halt = [])
    (ha : ∀ j : X → ℕ, ComputableInPolyTime j e encUnary →
      ComputableInPolyTime (fun x => f x (appendOne (S x) (j x))) e encBatch)
    (hq : ∀ B : X → Batch, ComputableInPolyTime B e encBatch →
      ComputableInPolyTime (fun x => f x (a x (m x) (S x) (B x) (FlatBook.cut (g x) (r x) (S x))))
        e encBatch) :
    ComputableInPolyTime (fun x => f x (strategy (g x) (r x) (a x) (m x) (J x) (H x) (S x) (k x)))
      e encBatch := by
  unfold strategy
  apply gate_time h hj hs _ hz ha
  have hp := FlatGrow.grow_time h hs hk hj hh
  have hl := FlatGrow.family_time h (fst' hp) (snd' hp) hs
  have ht := unary_le' (unary_succ.comp ((length_list _).comp hl)) (const 177)
  have hy := ite' ht hb (hq _ hl)
  exact hy.of_enc_eq fun x => by
    apply congrArg encBatch
    simp [apply_ite, Nat.succ_le_iff]
    split <;> intro <;> exfalso <;> omega

theorem HeavyTime.row (ha : HeavyTime e a) (h : FlatBook.Fast e g r) :
    RowTime e (fun x => strategy (g x) (r x) (a x)) := by
  have h₀ : ComputableInPolyTime (fun x => x) (encTicket e) (encTicket e) := id'
  have hx := fst' (fst' h₀)
  have hm := fst' (snd' (fst' h₀))
  have hj := fst' (snd' (snd' (fst' h₀)))
  have hh := fst' (snd' (snd' (snd' (fst' h₀))))
  have hs := snd' h₀
  have hk := snd' (snd' (snd' (snd' (fst' h₀))))
  have hu := h.pull hx
  have hr := hu.cut_time hs
  constructor
  · exact strategy_time (a := fun p : Ticket X => a p.1.1) (f := fun _ => Instruction.next)
      hu hm hj hh hs hk (branch_next hj hs) (fun _ => rfl)
      (fun _ hi => (cons encWord).comp ((minus_time hs (FlatBook.one_time hi)).prod (const [])))
      (fun _ hl => ha.next.comp (hx.prod (hm.prod (hs.prod (hl.prod hr)))))
  · have hp := fst (encTicket e) encWord
    have hw := snd (encTicket e) encWord
    exact strategy_time (a := fun p : Ticket X × Word => a p.1.1.1)
      (f := fun x b => b.lift x.2) (hu.pull hp)
      (hm.comp hp) (hj.comp hp) (hh.comp hp) (hs.comp hp) (hk.comp hp)
      (branch_lift (hj.comp hp) (hs.comp hp) hw) (fun _ => rfl)
      (fun _ hi => (cons encWord).comp
        (((listAppend encUnary).comp (hw.prod (FlatBook.one_time hi))).prod (const [])))
      (fun _ hl => ha.lift.comp (((hx.comp hp).prod ((hm.comp hp).prod
        ((hs.comp hp).prod (hl.prod (hr.comp hp))))).prod hw))

end TTOrder.Queue
