module

public import TTOrder.Cost.Path.Run

/-! Six fixed row indices. At an item cut the first clock label is still
live. The two unused codes carry a pending one on the current item. -/

@[expose] public section
namespace TTOrder.Path

def pair (c : Color) (b : Bit) : Q := ⟨2*c.val + b.val, by omega⟩

def base (q : Label) : Q := pair (guardColor q) (guardBit q)

def extra (q : Label) : Q := if q = 0 ∨ q = 2 then 3 else 5

def pending (q : Label) (L : Finset Color) (b : Bit) : Q :=
  if guardColor q ∈ L ∧ b = 1 then extra q else base q

def recover (zero : Bool) (u : Q) : Label :=
  if u = 3 then (if zero then 0 else 2) else
  if u = 5 then (if zero then 1 else 3) else
  if u = 0 then 0 else if u = 1 then 1 else if u = 2 then 2 else 3

def previous (u : Q) : Bit := if u = 3 ∨ u = 5 then 1 else 0

theorem recovered (q : Label) {L : Finset Color} (hl : (L : Set Color).Subsingleton)
    (b : Bit) :
    recover (decide (0 ∈ L)) (pending q L b) = q ∧
    (guardColor q ∈ L → previous (pending q L b) = b) := by
  by_cases h : guardColor q ∈ L
  · have e : 0 ∈ L ↔ guardColor q = 0 := ⟨fun h0 => hl h h0, fun he => he ▸ h⟩
    have a : decide (0 ∈ L) = decide (guardColor q = 0) := by simp only [e]
    rw [pending,a]
    simp only [h,true_and,forall_const]
    exact (by decide : ∀ (p : Label) (v : Bit),
      recover (decide (guardColor p = 0)) (if v = 1 then extra p else base p) = p ∧
      previous (if v = 1 then extra p else base p) = v) q b
  · simp only [pending,h,false_and,ite_false,IsEmpty.forall_iff,and_true]
    exact (by decide : ∀ (z : Bool) (p : Label), recover z (base p) = p) _ q

def itemToken (L R : Finset Color) : Token := fun b u =>
  let q := recover (decide (0 ∈ L)) u
  if Test (guardColor q) L R (previous u) b then some (pending q R b) else none

theorem item_eval (q : Label) {L : Finset Color} (hl : (L : Set Color).Subsingleton)
    (R : Finset Color) (a b : Bit) :
    itemToken L R b (pending q L a) =
      if Test (guardColor q) L R a b then some (pending q R b) else none := by
  obtain ⟨hu,hp⟩ := recovered q hl a
  simp only [itemToken,hu]
  by_cases h : guardColor q ∈ L
  · rw [hp h]
  · simp [Test,h]

def live (c : Color) (L : Finset Color) (b : Bit) : Q :=
  pair c (if c ∈ L then b else 0)

def clockToken (L R : Finset Color) : Token := fun b u =>
  let c : Color := ⟨u.val/2,by omega⟩
  let a : Bit := ⟨u.val%2,by omega⟩
  if Test c L R a b then some (live c R b) else none

theorem clock_eval (c : Color) (L R : Finset Color) (a b : Bit) :
    clockToken L R b (live c L a) =
      if Test c L R a b then some (live c R b) else none := by
  have eq : ∀ (e : Color) (v : Bit), clockToken L R b (pair e v) =
      if Test e L R v b then some (live e R b) else none := by
    intro e v
    have h₁ : (⟨(pair e v).val/2,by omega⟩ : Color) = e := by
      ext; simp only [pair]; omega
    have h₂ : (⟨(pair e v).val%2,by omega⟩ : Bit) = v := by
      ext; simp only [pair]; omega
    simp only [clockToken,h₁,h₂]
  rw [live,eq]
  by_cases h : c ∈ L <;> simp [h,Test]

theorem live_label (q : Label) : live (guardColor q) {0} (guardBit q) = base q := by
  exact (by decide : ∀ r, live (guardColor r) {0} (guardBit r) = base r) q

theorem live_end (c : Color) (b : Bit) :
    live c {0} b = base (guardLabel c b) := by
  exact (by decide : ∀ d a, live d {0} a = base (guardLabel d a)) c b

end TTOrder.Path
