module

public import TTOrder.Cost.Encoding.Input

/-! Plain lists of dimensions, bond sizes and row-major entries.
The successive left and right dimensions can be compared in one list
equality, including the two boundary ones. -/

@[expose] public section
namespace TTOrder.Flat

open Encoding

abbrev Block (K : Type) := ℕ × ℕ × ℕ × List K
abbrev Data (K : Type) := List (Block K)
variable {K I : Type} {m p q : ℕ} {n : I → ℕ} {w : List I}

def sane (a : Block K) : Bool :=
  decide (0 < a.1) && decide (0 < a.2.1) && decide (0 < a.2.2.1) &&
    decide (a.2.2.2.length = a.1 * a.2.1 * a.2.2.1)

def legal (u : Data K) : Bool :=
  decide (0 < u.length) && u.all sane &&
    decide (u.map (fun a => a.2.1) ++ [1] = 1 :: u.map (fun a => a.2.2.1))

def write (c : Code K) (u : Data K) : Bits :=
  natCode u.length ++ u.flatMap (fun a => natCode a.1) ++
    (u.map (fun a => a.2.2.1)).dropLast.flatMap natCode ++
    u.flatMap (fun a => a.2.2.2.flatMap c.put)

def block (G : Core K m p q) : Block K := (m,p,q,entries G)

def data : {w : List I} → {p : ℕ} → Train K n w p → Data K
  | _,_,.nil => []
  | _,_,.cons G C => block G :: data C

theorem length (C : Train K n w p) : (data C).length = w.length := by
  induction C <;> simp_all [data]

theorem dims (C : Train K n w p) : (data C).map Prod.fst = w.map n := by
  induction C <;> simp_all [data,block]

theorem bonds (C : Train K n w p) : (data C).map (fun a => a.2.2.1) = rights C := by
  induction C <;> simp_all [data,block,rights]

theorem values (C : Train K n w p) : (data C).flatMap (fun a => a.2.2.2) = coefficients C := by
  induction C <;> simp_all [data,block,coefficients]

theorem write_data (c : Code K) (C : Train K n w 1) :
    write c (data C) = encode c C := by
  rw [write,encode,header,length,bonds,← dims C,← values C,List.flatMap_map,List.flatMap_assoc]

theorem link (C : Train K n w p) :
    (data C).map (fun a => a.2.1) ++ [1] = p :: (data C).map (fun a => a.2.2.1) := by
  induction C <;> simp_all [data,block]

theorem shaped (C : Train K n w p) (hn : ∀ i, 0 < n i)
    (hb : ∀ t ≤ w.length, 0 < C.bond t) : (data C).all sane = true := by
  induction C with
  | nil => rfl
  | @cons i w p q G C ih =>
    have hp : 0 < p := hb 0 (Nat.zero_le _)
    have hq : 0 < q := by simpa only [Train.bond] using hb 1 (Nat.succ_le_succ (Nat.zero_le _))
    have hh := ih (fun t h => hb (t+1) (Nat.succ_le_succ h))
    simp [data,block,sane,entries_length,hp,hq,hn,hh]

theorem legal_data (X : Input K) : legal (data X.train) = true := by
  rw [legal,length,List.length_finRange,shaped X.train X.positive (by simpa using X.bonds),link]
  simp [X.nonempty]

end TTOrder.Flat
