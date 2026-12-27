module

public import TTOrderMachine.QueueTime
public import TTOrder.Cost.Queue.Engine
import TTOrderMachine.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat

/-! The catalogue is held fixed through the rounds. Each update
replaces the whole list of values, and applies a length guard to each
entry independently of the validity of the input. -/

@[expose] public section
namespace TTOrder.Queue

open Cslib.Encoding Turing.MultiTapeTM ComputableInPolyTime

abbrev encBlock := encProd encWord (encProd encWord encWord)
abbrev encSlot := encProd encWord (encProd encWord encBatch)
abbrev encStore := encList (encProd encWord encSlot)

variable {X A : Type} {e : X ↪ List Bool} {c : A ↪ List Bool}

def capacity (N : ℕ) (l : List Block) :=
  RawBasis.framed l.length ((2*((encList encBlock) l).length + 1) + bound N)

theorem capacity_bound (u : Engine) (m : Store) {N : ℕ} (h : u.guard = trim N) :
    (encStore (u.refresh m)).length ≤ capacity N u.entries := by
  apply (Fixed.list_length_bound _ _ ((2*((encList encBlock) u.entries).length+1) + bound N)
    ?_).trans
  · simp only [capacity,RawBasis.framed,Engine.refresh,List.length_map,le_refl]
  intro a ha
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp ha
  have he : (encBlock p).length ≤ (encList encBlock u.entries).length := by
    rw [Cslib.Encoding.length_encList]
    have hi := List.le_sum_of_mem (List.mem_map_of_mem
      (f := fun b => (encBlock b).length) hp)
    exact hi.trans (by omega)
  simp only [Engine.save,h,encBlock,encSlot,length_encProd] at he ⊢
  have ht := trim_size N (u.job m p.2.1 p.2.2 2).out
  omega

theorem capacity_time {n : X → ℕ} {l : X → List Block}
    (hn : ComputableInPolyTime n e encUnary) (hl : ComputableInPolyTime l e (encList encBlock)) :
    ComputableInPolyTime (fun x => capacity (n x) (l x)) e encUnary := by
  have hlen := (encoding_length (encList encBlock)).comp hl
  exact frame_time ((length_list _).comp hl)
    (unary_add' (unary_succ.comp (unary_mul' (const 2) hlen)) (bound_time.comp hn))

abbrev Frame (X : Type) := X × Store × Word × Word × ℕ
abbrev encFrame (e : X ↪ List Bool) := encProd e
  (encProd encStore (encProd encWord (encProd encWord encUnary)))

def localJob (u : X → Engine) (p : Frame X) :=
  (u p.1).job p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2

structure Efficient (e : X ↪ List Bool) (u : X → Engine) (n : X → ℕ) : Prop where
  size : ComputableInPolyTime n e encUnary
  ground : ComputableInPolyTime (fun x => (u x).ground) e encWord
  items : ComputableInPolyTime (fun x => (u x).entries) e (encList encBlock)
  guard : ∀ x, (u x).guard = trim (n x)
  jobs : Fast (encFrame e) (localJob u) (fun p => n p.1)

namespace Efficient
variable {n : X → ℕ} {u : X → Engine} (h : Efficient e u n)
include h

theorem refresh : ComputableInPolyTime (fun p : X × Store => (u p.1).refresh p.2)
    (encProd e encStore) encStore := by
  have hp := fst (encProd e encStore) encBlock
  have hb := snd (encProd e encStore) encBlock
  have hm := h.jobs.out.comp ((fst' hp).prod ((snd' hp).prod
    ((fst' (snd' hb)).prod ((snd' (snd' hb)).prod (const 2)))))
  have ha := trim_time (h.size.comp (fst' hp)) hm
  refine mapWithInput (f := fun p : X × Store => (u p.1).save p.2)
    (h.items.comp (fst _ _)) ?_
  have he := (fst' hb).prod ((fst' (snd' hb)).prod ((snd' (snd' hb)).prod ha))
  exact he.of_enc_eq fun p => by simp only [Engine.save,h.guard]; rfl

theorem store : ComputableInPolyTime (fun x => (u x).store (u x).ground.length)
    e encStore :=
  iterate_time (v := fun x => (u x).store) (step := fun x => (u x).refresh)
    ((length_list _).comp h.ground) (capacity_time h.size h.items) (const []) h.refresh
      (fun x m => capacity_bound _ m (h.guard x)) (fun _ => rfl) (fun _ _ => rfl)

theorem solve : ComputableInPolyTime (fun x => (u x).solve) e encBatch :=
  h.jobs.out.comp (id'.prod (h.store.prod (const ([],[],3))))
end Efficient
end TTOrder.Queue
