module

public import TTOrder.Cost.Encoding.Train
public import TTOrder.Cost.Deterministic

/-! A fixed alphabet for verification of deterministic inputs. Axis
names are kept separate from the coefficient data. -/

@[expose] public section
namespace TTOrder.Fixed

abbrev Letter (D W : ℕ) := Fin D → Fin W → Option (Fin W)
abbrev Tape (I : Type) (D W : ℕ) := List (I × Letter D W)

variable {I K : Type} {D W : ℕ}

def run (u : Tape I D W) (x : I → Fin D) (q : Option (Fin W)) : Option (Fin W) :=
  u.foldl (fun p a => p.bind (a.2 (x a.1))) q

def tensor [NeZero W] (K : Type) [Zero K] [One K] (u : Tape I D W) :
    Tensor K (fun _ : I => D) :=
  fun x => if run u x (some 0) = some 0 then 1 else 0

def axes (u : Tape I D W) := u.map Prod.fst

def tag (u : List (Letter D W)) : Tape (Fin u.length) D W :=
  List.ofFn fun i => (i,u.get i)

@[simp] theorem axes_tag (u : List (Letter D W)) : axes (tag u) = List.finRange u.length := by
  rw [axes,tag,List.map_ofFn]
  rfl

@[simp] theorem tag_data (u : List (Letter D W)) : (tag u).map Prod.snd = u := by
  rw [tag,List.map_ofFn]
  exact List.ofFn_get u

def checkTensor [NeZero W] (K : Type) [Zero K] [One K] (u : List (Letter D W)) :=
  tensor K (tag u)

end TTOrder.Fixed
