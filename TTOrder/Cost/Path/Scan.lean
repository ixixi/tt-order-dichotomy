module

public import TTOrder.Cost.Path.Register

/-! Each entry in the middle word depends only on the two incident
edge colors, including the possible double step on the clock. -/

@[expose] public section
namespace TTOrder.Path

variable {I : Instance}

def itemStep (a k : ℕ) : Token :=
  itemToken (if k = 0 then ∅ else {itemColor a k})
    (if k < 4*a+17 then {itemColor a (k+1)} else ∅)

def clockStep (B k : ℕ) : Token :=
  clockToken (clockSlot B k) (clockSlot B (k+1))

def itemList (i : Item I) : Word I :=
  List.ofFn fun k : Fin (4*I.a i+18) => (.inl (.inr ⟨i,k⟩),itemStep (I.a i) k.val)

def clockList (I : Instance) : Word I :=
  List.ofFn fun k : Fin (clockSteps I-1) => (.inl (.inl k),clockStep I.B k.val)

theorem scan (x : Bits I) (n : ℕ) (f : Fin n → Axis I × Token)
    (q : ℕ → Q) (P : ℕ → Prop) [DecidablePred P]
    (h : ∀ k : Fin n, (f k).2 (x (f k).1) (q k.val) =
      if P k.val then some (q (k.val+1)) else none) :
    run x (List.ofFn f) (some (q 0)) =
      if ∀ k < n, P k then some (q n) else none := by
  induction n generalizing q P with
  | zero => simp
  | succ n ih =>
    have hz := h 0
    simp only [Fin.val_zero] at hz
    rw [List.ofFn_succ,show run x (f 0 :: List.ofFn (fun i => f (Fin.succ i))) (some (q 0)) =
      run x (List.ofFn (fun i => f (Fin.succ i))) ((f 0).2 (x (f 0).1) (q 0)) from rfl,hz]
    have e : (∀ k < n+1, P k) ↔ P 0 ∧ ∀ l < n, P (l+1) := by
      constructor
      · exact fun t => ⟨t _ (by omega),fun l hl => t _ (by omega)⟩
      · rintro ⟨h0,h1⟩ (_|k) hk
        · exact h0
        · exact h1 k (by omega)
    simp only [e]
    by_cases h0 : P 0
    · simp only [h0,true_and,ite_true]
      exact ih (fun i => f i.succ) (fun i => q (i+1)) (fun i => P (i+1)) (fun i => h i.succ)
    · simp [h0]

end TTOrder.Path
