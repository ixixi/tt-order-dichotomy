module

public import TTOrder.Cost.Path.Basic

/-! The body of a train can be listed using one fixed alphabet. -/

@[expose] public section
namespace TTOrder.Path

abbrev Q := Fin 6
abbrev Token := Bit → Q → Option Q
abbrev Word (I : Instance) := List (Axis I × Token)

variable {I : Instance}

def run (x : Bits I) (w : Word I) (q : Option Q) : Option Q :=
  w.foldl (fun s a => s.bind (a.2 (x a.1))) q

theorem run_append (x : Bits I) (u v : Word I) (q : Option Q) :
    run x (u ++ v) q = run x v (run x u q) := List.foldl_append

@[simp] theorem run_nil (x : Bits I) (q : Option Q) : run x [] q = q := rfl

theorem run_cons (x : Bits I) (a : Axis I) (f : Token) (u : Word I) (q : Option Q) :
    run x ((a,f) :: u) q = run x u (q.bind (f (x a))) := rfl

@[simp] theorem run_none (x : Bits I) (w : Word I) : run x w none = none := by
  induction w with
  | nil => rfl
  | cons z w ih => exact ih

end TTOrder.Path
