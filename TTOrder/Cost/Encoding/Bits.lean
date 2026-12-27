module

public import TTOrder.TT

/-! A self-delimiting binary code for natural numbers. The positive
integer n+1 is written low bit first. A unary count of the bits and a
zero precede it. The parser returns the unused suffix and checks the
canonical representation, including the absence of high zeroes. -/

@[expose] public section
namespace TTOrder.Encoding

abbrev Bits := List Bool

def frame (s : Bits) : Bits := List.replicate s.length true ++ false :: s

def count : Bits → Option (ℕ × Bits)
  | [] => none
  | false :: xs => some (0,xs)
  | true :: xs => (count xs).map fun p => (p.1 + 1,p.2)

theorem count_append (n : ℕ) (xs : Bits) :
    count (List.replicate n true ++ false :: xs) = some (n,xs) := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ,count,ih]

def readFrame (s : Bits) : Option (Bits × Bits) := do
  let (n,xs) ← count s
  if n ≤ xs.length then some (xs.take n,xs.drop n) else none

theorem read_frame (s xs : Bits) : readFrame (frame s ++ xs) = some (s,xs) := by
  simp [frame,readFrame,count_append]

theorem count_spec {s xs : Bits} {n : ℕ} (h : count s = some (n,xs)) :
    s = List.replicate n true ++ false :: xs := by
  induction s generalizing n with
  | nil => contradiction
  | cons b l ih =>
    cases b
    · simp [count] at h
      obtain ⟨rfl,rfl⟩ := h
      rfl
    · cases e : count l with
      | none => simp [count,e] at h
      | some p =>
        obtain ⟨k,t⟩ := p
        simp [count,e] at h
        obtain ⟨rfl,rfl⟩ := h
        rw [ih e,List.replicate_succ,List.cons_append]

theorem read_frame_iff {s a xs : Bits} :
    readFrame s = some (a,xs) ↔ s = frame a ++ xs := by
  refine ⟨fun h => ?_, fun h => h.symm ▸ read_frame a xs⟩
  cases e : count s with
  | none => simp [readFrame,e] at h
  | some p =>
    obtain ⟨n,t⟩ := p
    by_cases hn : n ≤ t.length
    · simp [readFrame,e,hn] at h
      obtain ⟨rfl,rfl⟩ := h
      rw [count_spec e]
      simp [frame,Nat.min_eq_left hn]
    · simp [readFrame,e,hn] at h

def value (s : Bits) : ℕ := s.foldr Nat.bit 0

theorem value_bits (n : ℕ) : value n.bits = n := by
  induction n using Nat.binaryRec with
  | zero => rfl
  | bit b n ih =>
    by_cases h : n = 0 → b = true
    · rw [Nat.bits_append_bit n b h]
      exact congrArg (Nat.bit b) ih
    push Not at h
    obtain ⟨rfl,_⟩ := h
    cases b <;> rfl

def natCode (n : ℕ) : Bits := frame (n+1).bits

def readNat (s : Bits) : Option (ℕ × Bits) := do
  let (l,xs) ← readFrame s
  let n := value l - 1
  if l = (n+1).bits then some (n,xs) else none

theorem natCode_length (n : ℕ) : (natCode n).length = 2 * (n+1).bits.length + 1 := by
  simp [natCode,frame]
  omega

theorem natCode_pos (n : ℕ) : 0 < (natCode n).length := by rw [natCode_length]; omega

theorem read_nat (n : ℕ) (xs : Bits) : readNat (natCode n ++ xs) = some (n,xs) := by
  simp [readNat,natCode,read_frame,value_bits]

theorem read_nat_iff {s xs : Bits} {n : ℕ} :
    readNat s = some (n,xs) ↔ s = natCode n ++ xs := by
  refine ⟨fun h => ?_,fun h => h.symm ▸ read_nat n xs⟩
  cases e : readFrame s with
  | none => simp [readNat,e] at h
  | some p =>
    obtain ⟨l,t⟩ := p
    by_cases hn : l = (value l - 1 + 1).bits
    · have hh : readNat s = some (value l - 1,t) := by
        simp only [readNat,e,Option.bind_eq_bind,Option.bind_some,ite_eq_left hn]
      rw [hh,Option.some.injEq,Prod.mk.injEq] at h
      obtain ⟨rfl,rfl⟩ := h
      exact (read_frame_iff.mp e).trans (congrArg (fun u => frame u ++ t) hn)
    simp [readNat,e,hn] at h

end TTOrder.Encoding
