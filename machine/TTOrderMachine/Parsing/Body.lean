module

public import TTOrderMachine.Parsing.Header
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain

/-! For each block the offset is counted in coefficient words. The
remainder after skipping this many words is obtained by a bounded loop,
also when a malformed header claims more entries than exist. -/

@[expose] public section
namespace TTOrder.Parsing

open Encoding Cslib.Encoding Turing.MultiTapeTM ComputableInPolyTime

variable {K X : Type} {c : Code K} {e : K ↪ Bits} {d : X ↪ Bits}

def slots (a : Shape) : ℕ := a.1 * a.2.1 * a.2.2

def total (u : List Shape) : ℕ := (u.map slots).sum

theorem slots_time : ComputableInPolyTime slots encShape encUnary := by
  have ha : ComputableInPolyTime (fun a => a) encShape encShape := id'
  exact unary_mul' (unary_mul' (fst' ha) (fst' (snd' ha))) (snd' (snd' ha))

theorem total_time : ComputableInPolyTime total (encList encShape) encUnary := by
  have h : ComputableInPolyTime
      (fun l : List Shape => l.flatMap fun a => List.replicate (slots a) true)
      (encList encShape) encBits :=
    flatMapToBitsWithInput (enc := encShape) (f := fun _ a => List.replicate (slots a) true)
      id' ((bitsReplicate true).comp (slots_time.comp (snd' id')))
  unfold total
  simpa only [Function.comp_def,List.length_flatMap,List.length_replicate] using
    length_bits.comp h

variable (r : Letter c)

def readBlock (a : Shape) (s : Bits) : Flat.Block K :=
  (a.1,a.2.1,a.2.2,r.many (slots a) s)

def blockAt (u : List Shape) (s : Bits) (i : ℕ) : Flat.Block K :=
  readBlock r (u.getD i default) (r.rest^[total (u.take i)] s)

def body (u : List Shape) (s : Bits) : Flat.Data K :=
  (List.range u.length).map (blockAt r u s)

private theorem blockAt_cons (a : Shape) (u : List Shape) (s : Bits) (i : ℕ) :
    blockAt r (a :: u) s (i+1) = blockAt r u (r.rest^[slots a] s) i := by
  rw [blockAt,blockAt,List.getD_cons_succ,List.take_succ_cons,total,List.map_cons,
    List.sum_cons,Nat.add_comm (slots a),Function.iterate_add_apply]
  rfl

theorem body_cons (a : Shape) (u : List Shape) (s : Bits) :
    body r (a :: u) s = readBlock r a s :: body r u (r.rest^[slots a] s) := by
  rw [body,body,List.length_cons,List.range_succ_eq_map,List.map_cons,List.map_map]
  simp only [Function.comp_def,blockAt_cons]
  rfl

theorem body_write (u : Flat.Data K) (hu : u.all Flat.sane = true) :
    body r (u.map shape) (u.flatMap (fun a => a.2.2.2.flatMap c.put)) = u := by
  induction u with
  | nil => rfl
  | cons a u ih =>
    rw [List.all_cons,Bool.and_eq_true] at hu
    have hl : a.2.2.2.length = slots (shape a) := (Bool.and_eq_true_iff.mp hu.1).2 |> of_decide_eq_true
    rw [List.map_cons,List.flatMap_cons,body_cons,readBlock,← hl,r.many_words,r.after_words,ih hu.2]
    rfl

theorem readBlock_time {r : Letter c} (hr : Fast r e)
    {a : X → Shape} {s : X → Bits} (ha : ComputableInPolyTime a d encShape)
    (hs : ComputableInPolyTime s d encBits) :
    ComputableInPolyTime (fun p => readBlock r (a p) (s p)) d (Flat.encBlock e) :=
  (fst' ha).prod ((fst' (snd' ha)).prod
    ((snd' (snd' ha)).prod (hr.many (slots_time.comp ha) hs)))

theorem body_time {r : Letter c} (hr : Fast r e) {u : X → List Shape} {s : X → Bits}
    (hu : ComputableInPolyTime u d (encList encShape)) (hs : ComputableInPolyTime s d encBits) :
    ComputableInPolyTime (fun p => body r (u p) (s p)) d (Flat.encData e) := by
  have hp := fst d encUnary
  have hi := snd d encUnary
  have hx := hu.comp hp
  have hk := total_time.comp (listTakeWithInput hx hi)
  exact listTabulate (g := fun p => blockAt r (u p) (s p)) ((length_list _).comp hu)
    (readBlock_time hr (listGetDWithInput hx hi default) (hr.skip hk (hs.comp hp)))

end TTOrder.Parsing
