module

public import TTOrder.Cost.Path.Register
public import TTOrder.Clock.Encode.Path

/-! The two guard words use three fixed tokens each. At the left end,
the register stores the prefix until all three bits have arrived. At
the right end, the first bit fixes the remaining two bits of the
required guard representative. -/

@[expose] public section
namespace TTOrder.Path

def pairBits (u v : Bit) : Q := ⟨2*u.val + v.val, by omega⟩
def highBit (s : Q) : Bit := ⟨s.val / 2 % 2, by omega⟩
def lowBit (s : Q) : Bit := ⟨s.val % 2, by omega⟩

def tripleBits (u v w : Bit) : GuardWord :=
  fun i => if i = 0 then u else if i = 1 then v else w

def l1 : Token := fun u _ => some (pairBits 0 u)

def l2 : Token := fun v s => some (pairBits (lowBit s) v)

def l3 : Token := fun w s =>
  some (base (guardCode (tripleBits (highBit s) (lowBit s) w)))

def r1 : Token := fun u s =>
  let q := guardLabel ⟨s.val / 2,by omega⟩ (lowBit s)
  some (pairBits (guardRep q u 1) (guardRep q u 2))

def r2 : Token := fun v s =>
  if v = highBit s then some (pairBits 0 (lowBit s)) else none

def r3 : Token := fun w s =>
  if w = lowBit s then some 0 else none

def left (I : Instance) : Word I :=
  [(.inr (false,0),l1), (.inr (false,1),l2), (.inr (false,2),l3)]

def right (I : Instance) : Word I :=
  [(.inr (true,0),r1), (.inr (true,1),r2), (.inr (true,2),r3)]

theorem left_axes (I : Instance) : (left I).map Prod.fst = Encode.guards I false := by
  simp [left,Encode.guards,List.ofFn_succ]

theorem right_axes (I : Instance) : (right I).map Prod.fst = Encode.guards I true := by
  simp [right,Encode.guards,List.ofFn_succ]

theorem left_tokens (I : Instance) : (left I).map Prod.snd = [l1,l2,l3] := rfl

theorem right_tokens (I : Instance) : (right I).map Prod.snd = [r1,r2,r3] := rfl

private theorem left_code : ∀ u v w : Bit,
    ((l1 u 0).bind (l2 v)).bind (l3 w) = some (base (guardCode (tripleBits u v w))) := by
  decide

private theorem right_code : ∀ (q : Label) (u v w : Bit),
    ((r1 u (base q)).bind (r2 v)).bind (r3 w) = some 0 ↔ guardCode (tripleBits u v w) = q := by
  decide

variable {I : Instance}

theorem run_left (x : Bits I) :
    run x (left I) (some 0) = some (base (endpointLabel x false)) :=
  left_code (x (.inr (false,0))) (x (.inr (false,1))) (x (.inr (false,2)))

theorem run_right (x : Bits I) (q : Label) :
    run x (right I) (some (base q)) = some 0 ↔ endpointLabel x true = q :=
  right_code q (x (.inr (true,0))) (x (.inr (true,1))) (x (.inr (true,2)))

end TTOrder.Path
