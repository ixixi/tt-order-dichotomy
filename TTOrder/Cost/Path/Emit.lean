module

public import TTOrder.Cost.Path.Emit.Train

/-! The padded encoding is a concatenation of fixed words per token.
Both boundary tokens and the internal tokens have a fixed encoding
for every chosen field code and padding parameter. -/

@[expose] public section
namespace TTOrder.Path

variable {I : Instance} {K : Type} [Field K]

namespace Emit

/-- Padding only uses whether the next core exists. A one-core tail
therefore fixes the row rule at every nonterminal internal bond. -/
def nextCore (K : Type) [Field K] : Train K (fun _ : Unit => 2) [()] 6 :=
  .cons (fun _ => 0) .nil

def first (K : Type) [Field K] (t : ℕ) (f : Token) : Encoding.Core K (2+t) 1 (6+t) :=
  fun x => Matrix.of fun _ =>
    Train.Pad.row (i := ()) (nextCore K) (left K f) x (Train.Pad.initial x)

def body (K : Type) [Field K] (t : ℕ) (f : Token) : Encoding.Core K (2+t) (6+t) (6+t) :=
  fun x => Matrix.of fun r =>
    Train.Pad.row (i := ()) (nextCore K) (mid K f) x (finSumFinEquiv.symm r)

def last (K : Type) [Field K] (t : ℕ) (f : Token) : Encoding.Core K (2+t) (6+t) 1 :=
  fun x => Matrix.of fun r =>
    Train.Pad.row (n := fun _ : Unit => 2) (i := ()) .nil (right K f) x (finSumFinEquiv.symm r)

end Emit

def firstBits (c : Encoding.Code K) (t : ℕ) (f : Token) : Encoding.Bits :=
  (Encoding.entries (Emit.first K t f)).flatMap c.put

def bodyBits (c : Encoding.Code K) (t : ℕ) (f : Token) : Encoding.Bits :=
  (Encoding.entries (Emit.body K t f)).flatMap c.put

def lastBits (c : Encoding.Code K) (t : ℕ) (f : Token) : Encoding.Bits :=
  (Encoding.entries (Emit.last K t f)).flatMap c.put

namespace Emit

variable (K : Type) [Field K]

theorem right_tail (t : ℕ) (u : Word I) (b : Axis I) (g : Token) :
    Encoding.rights (Train.Pad.suffix t (tail K b g u)) =
      List.replicate u.length (6+t) ++ [1] := by
  induction u with
  | nil => rfl
  | cons a u ih =>
    obtain ⟨i,f⟩ := a
    rw [List.length_cons,List.replicate_succ,List.cons_append,← ih]
    cases u with
    | nil => rfl
    | cons a => obtain ⟨j,h⟩ := a; rfl

theorem rights (t : ℕ) (a : Axis I) (f : Token) (u : Word I) (b : Axis I) (g : Token) :
    Encoding.rights ((emit K a f u b g).pad t) =
      List.replicate (u.length+1) (6+t) ++ [1] := by
  rw [List.replicate_succ,List.cons_append,← right_tail K t u b g]
  cases u with
  | nil => rfl
  | cons a => obtain ⟨j,h⟩ := a; rfl

theorem header (t : ℕ) (a : Axis I) (f : Token) (u : Word I) (b : Axis I) (g : Token) :
    Encoding.header ((emit K a f u b g).pad t) =
      Encoding.natCode (u.length+2) ++
      (List.replicate (u.length+2) (Encoding.natCode (2+t))).flatten ++
      (List.replicate (u.length+1) (Encoding.natCode (6+t))).flatten := by
  rw [Encoding.header,rights,List.dropLast_concat,List.map_const',List.flatMap_replicate,
    List.flatMap_replicate]
  simp only [axes,List.length_cons,List.length_append,List.length_map,List.length_nil]

theorem body_coefficients (t : ℕ) (i : Axis I) (f : Token) (u : Word I) (b : Axis I) (g : Token) :
    Encoding.coefficients (Train.Pad.suffix t (tail K b g ((i,f) :: u))) =
      Encoding.entries (body K t f) ++ Encoding.coefficients (Train.Pad.suffix t (tail K b g u)) := by
  cases u with
  | nil => rfl
  | cons a => obtain ⟨j,h⟩ := a; rfl

theorem first_coefficients (t : ℕ) (a : Axis I) (f : Token) (u : Word I) (b : Axis I) (g : Token) :
    Encoding.coefficients ((emit K a f u b g).pad t) =
      Encoding.entries (first K t f) ++ Encoding.coefficients (Train.Pad.suffix t (tail K b g u)) := by
  cases u with
  | nil => rfl
  | cons a => obtain ⟨j,h⟩ := a; rfl

theorem last_coefficients (t : ℕ) (b : Axis I) (g : Token) :
    Encoding.coefficients (Train.Pad.suffix t (tail K b g [])) =
      Encoding.entries (last K t g) := by
  change Encoding.entries (last K t g) ++ [] = _
  rw [List.append_nil]

end Emit

theorem encode_tail (c : Encoding.Code K) (t : ℕ) (u : Word I) (b : Axis I) (g : Token) :
    (Encoding.coefficients (Train.Pad.suffix t (Emit.tail K b g u))).flatMap c.put =
      u.flatMap (fun z => bodyBits c t z.2) ++ lastBits c t g := by
  induction u with
  | nil => rw [Emit.last_coefficients]; rfl
  | cons a u ih =>
    obtain ⟨i,f⟩ := a
    rw [Emit.body_coefficients,List.flatMap_append,ih,List.flatMap_cons,List.append_assoc]
    rfl

/-- No field operations depend on the length of the word. The
coefficient strings use just the two codewords for zero and one. -/
theorem encode_emit (c : Encoding.Code K) (t : ℕ)
    (a : Axis I) (f : Token) (u : Word I) (b : Axis I) (g : Token) :
    Encoding.encode c ((emit K a f u b g).pad t) =
      Encoding.natCode (u.length+2) ++
      (List.replicate (u.length+2) (Encoding.natCode (2+t))).flatten ++
      (List.replicate (u.length+1) (Encoding.natCode (6+t))).flatten ++
      firstBits c t f ++ u.flatMap (fun z => bodyBits c t z.2) ++ lastBits c t g := by
  rw [Encoding.encode,Emit.header,Emit.first_coefficients,List.flatMap_append,encode_tail]
  simp only [firstBits,List.append_assoc]

end TTOrder.Path
