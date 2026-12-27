module

public import TTOrderMachine.Records
import CslibFrontier.Tactic.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString

/-! Transport across the two unary formats in the multitape machine model.
A bit string may end midway through a field. We validate by rewriting the parsed data. -/

@[expose] public section
namespace TTOrder.ThreePartitionCompat

open Cslib.Complexity Cslib.Encoding Turing.MultiTapeTM ComputableInPolyTime

theorem fields_eq (ns : List ℕ) :
    Unary.fields ns = ns.flatMap (fun n => List.replicate n true ++ [false]) := by
  induction ns with
  | nil => rfl
  | cons n ns ih => simp [Unary.fields, ih]

@[local fun_prop]
theorem fields_time : ComputableInPolyTime Unary.fields (encList encUnary) encBits := by
  rw [funext fields_eq]
  exact flatMapToBitsWithInput (f := fun _ n => List.replicate n true ++ [false])
    id' (bitsAppend ((bitsReplicate true).comp (by polytime)) (const [false]))

def expand (s : List Bool) : List Bool :=
  s.flatMap fun b => if b then [true,true] else [false]

theorem expand_fields (ns : List ℕ) : expand (Unary.fields ns) = encList encUnary ns := by
  induction ns with
  | nil => rfl
  | cons n ns ih =>
    rw [Unary.fields, encList_cons, encUnary_apply]
    induction n with
    | zero => exact congrArg (false :: ·) ih
    | succ n hn =>
      rw [List.replicate_succ, Cslib.Encoding.delimit_cons]
      exact congrArg (fun s => true :: true :: s) hn

theorem expand_time : ComputableInPolyTime expand encBits encBits := by
  exact flatMapToBitsWithInput (f := fun _ b => if b then [true,true] else [false])
    bitsToList (by polytime)

def read (s : List Bool) : List ℕ := (Decoder.list Decoder.unary).decode (expand s)

@[simp] theorem read_fields (ns : List ℕ) : read (Unary.fields ns) = ns := by
  rw [read, expand_fields, Decoder.decode_enc]

@[local fun_prop]
theorem read_time : ComputableInPolyTime read encBits (encList encUnary) :=
  (Decoder.list Decoder.unary).computableInPolyTime.comp expand_time

def send (x : ThreePartitionInstance) : List Bool :=
  if x.numbers.length = 3*x.numGroups then Unary.fields (x.target :: x.numbers) else []

theorem send_time : ComputableInPolyTime send encThreePartitionUnary encBits := by
  have len : ComputableInPolyTime (fun x : ThreePartitionInstance => x.numbers.length)
      encThreePartitionUnary encUnary := (length_list encUnary).comp (encThreePartitionUnary_numbers_polyTime id')
  have ns : ComputableInPolyTime (fun x : ThreePartitionInstance => x.target :: x.numbers)
      encThreePartitionUnary (encList encUnary) := by polytime
  have fields : ComputableInPolyTime (fun x : ThreePartitionInstance =>
      Unary.fields (x.target :: x.numbers)) encThreePartitionUnary encBits := fields_time.comp ns
  polytime [send]

def unaryLanguage : Set (List Bool) := {s | ∃ b, Packing (Unary.total s).val b}

theorem send_iff (x : ThreePartitionInstance) :
    x ∈ ThreePartition ↔ send x ∈ unaryLanguage := by
  rw [record_iff]
  unfold send unaryLanguage
  simp only [Set.mem_ofPred_eq]
  by_cases h : x.numbers.length = 3 * x.numGroups
  · rw [ite_eq_left h, and_iff_right h]
  · rw [ite_eq_right h]
    have hn : ¬ ∃ b, Packing (Unary.total []).val b := by
      rw [unary_iff]
      simp [Unary.fields]
    exact iff_of_false (fun t => h t.1) hn

def receive (s : List Bool) : ThreePartitionInstance :=
  if Unary.fields (read s) = s then
    ⟨(read s).tail, (read s).tail.length / 3, (read s).getD 0 0⟩
  else ⟨[],0,0⟩

theorem receive_time : ComputableInPolyTime receive encBits encThreePartitionUnary := by
  polytime [receive]

theorem receive_iff (s : List Bool) :
    s ∈ unaryLanguage ↔ receive s ∈ ThreePartition := by
  change (∃ b, Packing (Unary.total s).val b) ↔ _
  constructor
  · rw [unary_iff]
    rintro ⟨x, hx, rfl⟩
    have eq : receive (Unary.fields (x.target :: x.numbers)) = x := by
      simp only [receive, read_fields, ite_true, List.tail_cons, List.getD_cons_zero]
      simp [hx.1.length_eq]
    exact eq.symm ▸ hx
  · intro h
    have ne : 0 < (receive s).numGroups := h.1.1
    rw [unary_iff]
    refine ⟨receive s, h, ?_⟩
    unfold receive at ne ⊢
    split
    · rename_i hs
      cases he : read s with
      | nil => simp [he] at ne
      | cons n ns => simpa [he] using hs
    · simp_all

theorem unary_npComplete : NPComplete encBits unaryLanguage :=
  ⟨PolyTimeReducible.mem_NP ⟨receive,receive_time,receive_iff⟩ ThreePartition_mem_NP_unary,
   ThreePartition_npHard_unary.trans ⟨send,send_time,send_iff⟩⟩

end TTOrder.ThreePartitionCompat
