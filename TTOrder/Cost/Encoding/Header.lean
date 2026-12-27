module

public import TTOrder.Cost.Encoding.Cores

/-! The shape header is parsed before the data. When axis names
and dimensions are already known, this also gives a reader for trains
in any specified order, including a train with an empty order. -/

@[expose] public section
namespace TTOrder.Encoding

variable {I K : Type} {n : I → ℕ} {w : List I} {p : ℕ} {c : Code K}

structure Header where
  d : ℕ
  dims : List ℕ
  inner : List ℕ
  deriving Repr, DecidableEq

def Header.rights (h : Header) : List ℕ :=
  if h.d = 0 then [] else h.inner ++ [1]

def shapeData (C : Train K n w p) : Header :=
  ⟨w.length,w.map n,(rights C).dropLast⟩

theorem shape_rights (C : Train K n w p) : (shapeData C).rights = rights C := by
  by_cases h : w = []
  · simp only [Header.rights,shapeData,h,List.length_nil,ite_true]
    exact (List.length_eq_zero_iff.mp (by rw [rights_length,h,List.length_nil])).symm
  have hn := (List.ne_nil_iff_length_pos.mp h).ne'
  exact (ite_eq_right hn).trans (rights_last C h)

/-- Each count is checked against the remaining length before reading
that many binary integers, even on an invalid input. -/
def readHeader (s : Bits) : Option (Header × Bits) := do
  let (d,u) ← readNat s
  let (dims,v) ← natReader.many d u
  let (inner,t) ← natReader.many (d-1) v
  pure (⟨d,dims,inner⟩,t)

theorem read_dimensions (l : List ℕ) (s : Bits) :
    natReader.many l.length (l.flatMap natCode ++ s) = some (l,s) :=
  natReader.many_append l s

theorem read_header (C : Train K n w p) (s : Bits) :
    readHeader (header C ++ s) = some (shapeData C,s) := by
  have h₁ := read_dimensions (w.map n) ((rights C).dropLast.flatMap natCode ++ s)
  have h₂ := read_dimensions (rights C).dropLast s
  rw [List.length_map] at h₁
  rw [List.length_dropLast,rights_length] at h₂
  simp only [header,List.append_assoc,readHeader,read_nat,Option.bind_eq_bind,
    Option.bind_some,h₁,h₂]
  rfl

theorem reject_short_header {d : ℕ} {s : Bits} (h : s.length < d) :
    readHeader (natCode d ++ s) = none := by
  simp [readHeader,read_nat,natReader.many_length h]

def readOrder (r : Reader c) (n : I → ℕ) (w : List I) (s : Bits) :
    Option (Train K n w 1 × Bits) := do
  let (a,t) ← readHeader s
  if a.d = w.length ∧ a.dims = w.map n then readTail r n w 1 a.rights t else none

theorem read_order (r : Reader c) (C : Train K n w 1) (s : Bits) :
    readOrder r n w (encode c C ++ s) = some (C,s) := by
  have h : (shapeData C).d = w.length ∧ (shapeData C).dims = w.map n := ⟨rfl,rfl⟩
  simp only [encode,List.append_assoc,readOrder,read_header,Option.bind_eq_bind,
    Option.bind_some,ite_eq_left h,shape_rights,read_tail]

theorem encode_prefix (r : Reader c) {C D : Train K n w 1} {s t : Bits}
    (h : encode c C ++ s = encode c D ++ t) : C = D ∧ s = t := by
  have he := read_order r C s
  rw [h,read_order] at he
  exact Prod.mk.inj (Option.some.inj he).symm

theorem encode_injective (r : Reader c) :
    Function.Injective (encode c (w := w) (n := n)) := by
  intro C D h
  exact (encode_prefix r (s := []) (t := []) (by rw [h])).1

end TTOrder.Encoding
