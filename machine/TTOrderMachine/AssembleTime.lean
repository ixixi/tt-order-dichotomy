module

public import TTOrderMachine.EngineTime
public import TTOrderMachine.WalkTime
public import TTOrderMachine.FlatBook
public import TTOrder.Cost.Queue.Assemble

/-! Time composition from the two row operations. The proof includes
the construction of the catalogue and the tests applied to proposals. -/

@[expose] public section
namespace TTOrder.Queue

open Cslib.Encoding Turing.MultiTapeTM ComputableInPolyTime

abbrev Ticket (X : Type) := Frame X × Word
abbrev encTicket {X : Type} (e : X ↪ List Bool) := encProd (encFrame e) encWord

def ticket {X : Type} (u : X → Rows) (p : Ticket X) : Instruction :=
  u p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2.1 p.2 p.1.2.2.2.2

variable {X A : Type} {e : X ↪ List Bool} {c : A ↪ List Bool} {u : X → Rows}
  {g : X → Word} {r : X → FlatBook.Ask} {n : X → ℕ}

structure RowTime (e : X ↪ List Bool) (u : X → Rows) : Prop where
  next : ComputableInPolyTime (fun p => (ticket u p).next) (encTicket e) encBatch
  lift : ComputableInPolyTime (fun p : Ticket X × Word => (ticket u p.1).lift p.2)
    (encProd (encTicket e) encWord) encBatch

def compile (g : X → Word) (r : X → FlatBook.Ask) (u : X → Rows) (n : X → ℕ) (x : X) :=
  assemble (g x) (r x) (u x) (trim (n x))

theorem RowTime.efficient (h : RowTime e u) (hq : FlatBook.Fast e g r)
    (hn : ComputableInPolyTime n e encUnary) :
    Efficient e (compile g r u n) n := by
  refine ⟨hn,hq.axes,hq.entries_time,fun _ => rfl,?_⟩
  have hx : ComputableInPolyTime (fun p => p) (encFrame e) (encFrame e) := id'
  have hp := fst' hx
  have hh := FlatBook.neg_time (hq.axes.comp hp) (fst' (snd' (snd' (snd' hx))))
  refine ⟨hn.comp hp,fun _ => rfl,hh,h.next,h.lift,?_⟩
  have hl := fst (encTicket e) encWord
  have ht := snd (encTicket e) encWord
  have h₀ := fst' (fst' hl)
  have ha := hq.pull (h₀.comp (fst _ encWord))
  have hc := unary_le' (ha.cut_time (snd _ encWord)) (const 4)
  exact verify_time (cut := fun p : Ticket X × Word => allowed (g p.1.1.1) (r p.1.1.1))
    hc (hq.axes.comp h₀) (fst' (snd' (snd' (fst' hl)))) (snd' hl) ht

theorem RowTime.output (h : RowTime e u) (hq : FlatBook.Fast e g r)
    (hn : ComputableInPolyTime n e encUnary) :
    ComputableInPolyTime (fun x => ((compile g r u n x).solve).getD 0 []) e encWord :=
  listGetDWithInput (h.efficient hq hn).solve (const 0) []

end TTOrder.Queue
