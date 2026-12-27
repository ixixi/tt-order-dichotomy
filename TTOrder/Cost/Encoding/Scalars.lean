module

public import TTOrder.Cost.Encoding.Reader

/-! Concrete, executable coefficient codes for rational entries and
fixed finite alphabets. Field operations play no role in the finite
case. The enumeration can be supplied once for the given field. -/

@[expose] public section
namespace TTOrder.Encoding

def rationalWord (q : ℚ) : Bits :=
  decide (q.num < 0) :: (natCode q.num.natAbs ++ natCode q.den)

def signed (b : Bool) (m : ℕ) : ℤ := if b then -(m : ℤ) else m

theorem signed_abs (a : ℤ) : signed (decide (a < 0)) a.natAbs = a := by
  by_cases ha : a < 0
  · simp [signed,ha,abs_of_neg ha]
  simp [signed,ha,Int.natAbs_of_nonneg (le_of_not_gt ha)]

def readRat : Bits → Option (ℚ × Bits)
  | [] => none
  | b :: s => do
    let (m,u) ← readNat s
    let (d,v) ← readNat u
    if d = 0 then none else
      let q : ℚ := (signed b m : ℚ) / (d : ℚ)
      if rationalWord q ++ v = b :: s then some (q,v) else none

theorem read_rat (q : ℚ) (s : Bits) :
    readRat (rationalWord q ++ s) = some (q,s) := by
  simp only [rationalWord,List.cons_append,List.append_assoc,readRat,read_nat,
    Option.bind_eq_bind,Option.bind_some,ite_eq_right q.den_pos.ne',signed_abs,Rat.num_div_den,ite_true]

def rationals : Code ℚ :=
  ⟨rationalWord,injective_of_read read_rat,fun _ => Nat.succ_pos _⟩

def ratReader : Reader rationals := ⟨readRat,read_rat⟩

theorem rational_length (q : ℚ) :
    (rationals.put q).length =
      2 * (q.num.natAbs + 1).bits.length + 2 * (q.den + 1).bits.length + 3 := by
  simp only [rationals,rationalWord,List.length_cons,List.length_append,natCode_length]
  omega

section Finite

variable {K : Type} [DecidableEq K] (l : List K) (hl : ∀ x, x ∈ l)

def fixedWord (x : K) : Bits := l.map fun a => decide (a = x)

include hl in
theorem fixed_injective : Function.Injective (fixedWord l) := by
  intro x y he
  obtain ⟨i,hi,eq⟩ := List.mem_iff_getElem.mp (hl x)
  have hx : i < (fixedWord l x).length := by simpa [fixedWord]
  have hy : i < (fixedWord l y).length := by simpa [fixedWord]
  have e := congrArg (fun v : Bits => v[i]?) he
  rw [List.getElem?_eq_getElem hx,List.getElem?_eq_getElem hy] at e
  simpa [fixedWord,eq] using e

def fixed : Code K where
  put := fixedWord l
  injective := fixed_injective l hl
  pos x := by
    have h := List.length_pos_of_mem (hl x)
    simpa [fixedWord]

theorem fixed_length (x : K) : ((fixed l hl).put x).length = l.length := by simp [fixed,fixedWord]

def readFixed (s : Bits) : Option (K × Bits) :=
  (l.find? (fun x => decide (fixedWord l x = s.take l.length))).map fun x => (x,s.drop l.length)

include hl in
theorem read_fixed (x : K) (s : Bits) :
    readFixed l (fixedWord l x ++ s) = some (x,s) := by
  let f := fun y => decide (fixedWord l y = fixedWord l x)
  have he : l.find? f = some x := by
    cases e : l.find? f with
    | none => exact False.elim (List.find?_eq_none.mp e x (hl x) (decide_eq_true rfl))
    | some y =>
      have h := List.find?_some e
      have he : fixedWord l y = fixedWord l x := of_decide_eq_true h
      have hy := fixed_injective l hl he
      rw [hy]
  have n : (fixedWord l x).length = l.length := by simp [fixedWord]
  unfold readFixed
  rw [← n,List.take_left,List.drop_left]
  exact congrArg (Option.map fun z => (z,s)) he

def fixedReader : Reader (fixed l hl) := ⟨readFixed l,read_fixed l hl⟩

end Finite
end TTOrder.Encoding
