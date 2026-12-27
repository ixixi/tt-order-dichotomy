module

public import TTOrder.Cost.Encoding.Bounds

/-! Sequential parsing with a check on the remaining bit length before
iterating a declared number of times. Reading one coefficient from a
stream is stronger than injectivity of the individual codewords.
Length framing supplies this property for arbitrary codes. -/

@[expose] public section
namespace TTOrder.Encoding

variable {K : Type}

structure Reader (c : Code K) where
  get : Bits → Option (K × Bits)
  restores : ∀ a s, get (c.put a ++ s) = some (a,s)

theorem injective_of_read {f : K → Bits} {g : Bits → Option (K × Bits)}
    (h : ∀ x s, g (f x ++ s) = some (x,s)) : Function.Injective f := by
  intro a b e
  have ha := h a []
  rw [e,h] at ha
  exact congrArg Prod.fst (Option.some.inj ha).symm

def naturals : Code ℕ := ⟨natCode,injective_of_read read_nat,natCode_pos⟩

def natReader : Reader naturals := ⟨readNat,read_nat⟩

def Code.framed (c : Code K) : Code K where
  put x := frame (c.put x)
  injective := (injective_of_read read_frame).comp c.injective
  pos x := by simp [frame]

def Code.frameReader (c : Code K) (g : Bits → Option K) (hg : ∀ x, g (c.put x) = some x) :
    Reader c.framed where
  get s := do
    let (l,t) ← readFrame s
    let x ← g l
    pure (x,t)
  restores x s := by simp [framed,read_frame,hg]

/-- The decoder in this existence statement need not be computable.
The field-specific decoders below use concrete functions instead. -/
theorem Code.framed_has_reader (c : Code K) : Nonempty (Reader c.framed) :=
  ⟨c.frameReader (Function.partialInv c.put) (Function.partialInv_left c.injective)⟩

variable {c : Code K}

def Reader.collect (r : Reader c) : ℕ → Bits → Option (List K × Bits)
  | 0,s => some ([],s)
  | n+1,s => do
    let (x,t) ← r.get s
    let (l,u) ← r.collect n t
    pure (x::l,u)

theorem Reader.collect_append (r : Reader c) (l : List K) (s : Bits) :
    r.collect l.length (l.flatMap c.put ++ s) = some (l,s) := by
  induction l with
  | nil => rfl
  | cons x l ih => simp [collect,r.restores,ih]

def Reader.many (r : Reader c) (k : ℕ) (s : Bits) : Option (List K × Bits) :=
  if k ≤ s.length then r.collect k s else none

theorem Reader.many_append (r : Reader c) (l : List K) (s : Bits) :
    r.many l.length (l.flatMap c.put ++ s) = some (l,s) := by
  have h : l.length ≤ (l.flatMap c.put ++ s).length := by
    rw [List.length_append]
    exact (word_count c.pos _).trans (Nat.le_add_right _ _)
  exact (ite_eq_left h).trans (r.collect_append l s)

theorem Reader.many_length (r : Reader c) {k : ℕ} {s : Bits} (h : s.length < k) :
    r.many k s = none := ite_eq_right h.not_ge

end TTOrder.Encoding
