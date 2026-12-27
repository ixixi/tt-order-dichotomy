module

public import TTOrder.Clock.Input.Program
public import TTOrder.Clock.Encode.Path

/-! The first three cores store the start word. The last three compare
the terminal guard with the label determined by the incoming state. -/

@[expose] public section
namespace TTOrder.Input

open Clock (mix)
open Encode (guards)

variable {I : Instance} {K : Type} [Field K] {w : List (Axis I)} {S : Finset (Axis I)}

def start (I : Instance) := (guards I false).toFinset
def finish (I : Instance) := (guards I true).toFinsetᶜ

theorem guards_eq (I : Instance) (s : Bool) :
    guards I s = [.inr (s, 0), .inr (s, 1), .inr (s, 2)] := by
  simp [guards, List.ofFn_succ]

theorem guard_separated (I : Instance) : Separated (start I) ∧ Separated (finish I) := by
  constructor <;> apply Oriented.separated (s := false) <;> intro j <;> simp [start, finish, guards] <;> omega

def pair : Bit × Bit ≃ Fin 4 := finProdFinEquiv

def headBits (I : Instance) (u : Fin 4) (b : Bit) : Bits I
  | .inl _ => 0
  | .inr (_, i) => if i = 0 then (pair.symm u).1 else if i = 1 then (pair.symm u).2 else b

theorem head_mix (x : Bits I) :
    mix (start I) (headBits I (pair (x (.inr (false, 0)), x (.inr (false, 1))))
      (x (.inr (false, 2)))) x = x := by
  funext a
  rcases a with v | ⟨s, i⟩
  · simp [start, guards, mix]
  · cases s with
    | true => simp [start, guards, mix]
    | false =>
      rcases (by decide : ∀ j : Fin 3, j = 0 ∨ j = 1 ∨ j = 2) i with rfl | rfl | rfl <;>
        simp [start, guards, mix, headBits]

def head (h : Valid3P I) (tail : Program K w (width (start I)) (suffixOK (start I))) :
    Program K (guards I false ++ w) 1 (fun _ => Accept) := by
  rw [guards_eq]
  let hs := (guard_separated I).1
  let P₂ := fun (u : Fin 4) (x : Bits I) => Accept
    (mix (start I) (headBits I u (x (.inr (false, 2)))) x)
  let P₁ := fun (b : Bit) (x : Bits I) => P₂ (pair (b, x (.inr (false, 1)))) x
  let T₂ := Program.step (P := P₂) (.inr (false, 2)) (by decide)
    (fun b u => prefixOK (start I) (headBits I u b))
    (fun _ _ => unique_next h hs _) tail (fun _ _ => accept_mix h hs _ _)
  let T₁ := Program.save (P := P₁) (.inr (false, 1)) (by decide)
    (fun b u => pair (u, b)) T₂ (fun _ _ => Iff.rfl)
  refine Program.save (.inr (false, 0)) (by decide) (fun b _ => b) T₁ ?_
  intro _ x
  unfold P₁ P₂
  rw [head_mix]

theorem sector_congr {x y : Bits I} {c : Color} (hx : Sector c x)
    (hv : ∀ v : Ordinary I, x (.inl v) = y (.inl v))
    (hl : ∀ s, endpointLabel x s = endpointLabel y s) : Sector c y := by
  have hb (v : Vertex I) : vertexBit x v = vertexBit y v := by
    cases v with
    | inl v => exact hv v
    | inr s => exact congrArg guardBit (hl s)
  exact ⟨fun s => (congrArg guardColor (hl s)).symm.trans (hx.1 s),
    fun e => (hb _).symm.trans ((hx.2.1 e).trans (congrArg _ (hb _))),
    fun v h => by rw [← hv]; exact hx.2.2 v h⟩

def required (I : Instance) (j : Fin (width (finish I))) : Label :=
  endpointLabel (rep (finish I) j) true

theorem finish_check (h : Valid3P I) (j : Fin (width (finish I))) (x : Bits I) :
    suffixOK (finish I) j x ↔ endpointLabel x true = required I j := by
  let z := rep (finish I) j
  let y := mix (finish I) z x
  have hz : Sector (states (finish I) j).1 z := (realizes h (states (finish I) j)).1
  have hv (v : Ordinary I) : z (.inl v) = y (.inl v) := by simp [y, mix, finish, guards]
  have hl : endpointLabel z false = endpointLabel y false := by
    unfold endpointLabel
    congr 1
    funext k
    simp [readGuard, y, mix, finish, guards]
  have hr : endpointLabel x true = endpointLabel y true := by
    unfold endpointLabel
    congr 1
    funext k
    simp [readGuard, y, mix, finish, guards]
    omega
  change (∃ c, Sector c y) ↔ endpointLabel x true = endpointLabel z true
  rw [hr]
  constructor
  · rintro ⟨c, hc⟩
    have he := (hc.1 false).symm.trans ((congrArg guardColor hl).symm.trans (hz.1 false))
    subst c
    exact (Clock.label_of_ordinary h hz hc hv true).symm
  · exact fun he => ⟨_, sector_congr hz hv (by rintro (_ | _); exact hl; exact he.symm)⟩

theorem terminal_iff (v : GuardWord) (q : Label) :
    guardCode v = q ↔ v 1 = guardRep q (v 0) 1 ∧ v 2 = guardRep q (v 0) 2 := by
  constructor
  · rintro rfl
    rw [guardRep_code]
    exact ⟨rfl, rfl⟩
  · rintro ⟨h₁, h₂⟩
    have he : v = guardRep q (v 0) := by
      funext i
      rcases (by decide : ∀ j : Fin 3, j = 0 ∨ j = 1 ∨ j = 2) i with rfl | rfl | rfl
      · rfl
      · exact h₁
      · exact h₂
    rw [he, guardCode_rep]

def expect (I : Instance) (b : Bit) (j : Fin (width (finish I))) : Fin 4 :=
  let v := guardRep (required I j) b
  pair (v 1, v 2)

def tail (K : Type) [Field K] (h : Valid3P I) (hb : 0 < width (finish I) ∧ width (finish I) ≤ 6) :
    Program K (guards I true) (width (finish I)) (suffixOK (finish I)) := by
  rw [guards_eq]
  let P₂ := fun (b : Bit) (x : Bits I) => x (.inr (true, 2)) = b
  let P₁ := fun (u : Fin 4) (x : Bits I) => x (.inr (true, 1)) = (pair.symm u).1 ∧
    x (.inr (true, 2)) = (pair.symm u).2
  let T₂ := Program.step (P := P₂) (.inr (true, 2)) (by decide)
    (fun b i _ => b = i) (fun _ _ _ _ _ _ => Subsingleton.elim _ _) (Program.done K I)
    (by intro i x; simp [P₂])
  let T₁ := Program.step (P := P₁) (.inr (true, 1)) (by decide)
    (fun b i j => b = (pair.symm i).1 ∧ j = (pair.symm i).2)
    (fun _ _ _ _ hj hk => hj.2.trans hk.2.symm) T₂ (by intro i x; simp [P₁, P₂])
  refine Program.save (.inr (true, 0)) hb (expect I) T₁ ?_
  intro j x
  rw [finish_check h, endpointLabel, terminal_iff]
  simp only [readGuard, P₁, expect, Equiv.symm_apply_apply]

end TTOrder.Input
