module

public import TTOrder.Cost.Encoding.Reader

/-! Reconstruction of the actual dependent train from its listed
coefficients, in any specified order. The declared entry count is
checked against the remaining stream before scanning each core. -/

@[expose] public section
namespace TTOrder.Encoding

variable {I K : Type} {m p q : ℕ} {n : I → ℕ} {w : List I} {c : Code K}

def recover (m p q : ℕ) (l : List K) : Option (Core K m p q) :=
  if h : l.length = m*p*q then
    some (fun x => Matrix.of fun i j => l[(index x i j).val]'(h.symm ▸ (index x i j).isLt))
  else none

theorem recover_entries (G : Core K m p q) : recover m p q (entries G) = some G := by
  rw [recover,dite_eq_left (entries_length G)]
  congr 1
  funext x
  ext i j
  exact (List.getElem?_eq_some_iff.mp (entry_at G x i j)).choose_spec

def readCore (r : Reader c) (m p q : ℕ) (s : Bits) : Option (Core K m p q × Bits) := do
  let (l,s) ← r.many (m*p*q) s
  let G ← recover m p q l
  pure (G,s)

theorem read_core (r : Reader c) (G : Core K m p q) (s : Bits) :
    readCore r m p q ((entries G).flatMap c.put ++ s) = some (G,s) := by
  have he := r.many_append (entries G) s
  rw [entries_length] at he
  simp [readCore,he,recover_entries]

theorem reject_short_core (r : Reader c) {s : Bits} (h : s.length < m*p*q) :
    readCore r m p q s = none := by
  simp [readCore,r.many_length h]

/-- The supplied list of right widths includes the implicit one at
the last core. The empty tail requires precisely that boundary. -/
def readTail (r : Reader c) (n : I → ℕ) :
    (w : List I) → (p : ℕ) → List ℕ → Bits → Option (Train K n w p × Bits)
  | [],p,[],s => if h : p = 1 then some (h.symm ▸ Train.nil,s) else none
  | i::w,p,q::qs,s => do
      let (G,t) ← readCore r (n i) p q s
      let (C,u) ← readTail r n w q qs t
      pure (.cons G C,u)
  | _,_,_,_ => none

theorem read_tail (r : Reader c) (C : Train K n w p) (s : Bits) :
    readTail r n w p (rights C) ((coefficients C).flatMap c.put ++ s) = some (C,s) := by
  induction C with
  | nil => rfl
  | cons G C ih =>
    simp only [rights,coefficients,List.flatMap_append,List.append_assoc,readTail,
      read_core,Option.bind_eq_bind,Option.bind_some,ih]
    rfl

end TTOrder.Encoding
