module

public import Mathlib.Data.List.Perm.Basic

/-! Recover the ordering of the character list from the ordering
of its images. Coincident images are allowed. -/

@[expose] public section
namespace TTOrder.FlatChars

theorem perm_map {X Y : Type} {l : List X} {u : List Y} {f : X → Y}
    (h : u.Perm (l.map f)) : ∃ t : List X, t.Perm l ∧ u = t.map f := by
  induction u generalizing l with
  | nil => exact ⟨l,List.Perm.refl _,(List.nil_perm.mp h).symm⟩
  | cons y u ih =>
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp (h.mem_iff.mp List.mem_cons_self)
    obtain ⟨v,w,rfl⟩ := List.append_of_mem hx
    have hp : (v ++ x :: w).Perm (x :: (v ++ w)) := List.perm_middle
    have hu : u.Perm ((v ++ w).map f) := (h.trans (hp.map f)).cons_inv
    obtain ⟨t,ht,rfl⟩ := ih hu
    exact ⟨x :: t,(ht.cons x).trans hp.symm,rfl⟩

end TTOrder.FlatChars
