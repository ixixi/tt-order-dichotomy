module

public import TTOrder.Cost.Fixed.Basic
public import TTOrder.Cost.Fixed.Rank

/-! Read one tagged physical axis at a time. Choose k values once
and propagate all k² copies of the deterministic path in parallel.
A set of boards retains precisely the possible simultaneous states. -/

@[expose] public section
namespace TTOrder.Fixed

abbrev Board (k W : ℕ) := Fin k → Fin k → Option (Fin W)
abbrev States (k W : ℕ) := Finset (Board k W)

theorem board_card (k W : ℕ) : Fintype.card (Board k W) = (W+1)^(k*k) := by
  simp only [Board,Fintype.card_fun,Fintype.card_fin,Fintype.card_option,pow_mul]

theorem states_card (k W : ℕ) : Fintype.card (States k W) = 2^((W+1)^(k*k)) := by
  simp only [States,Fintype.card_finset,board_card]

variable {D W k : ℕ}

def initial (k W : ℕ) [NeZero W] : States k W := {fun _ _ => some 0}

def advance (p : Board k W) (a : Letter D W × Bool) (z : Fin k → Fin D) : Board k W :=
  fun i j => (p i j).bind (a.1 (z (if a.2 then i else j)))

def step (U : States k W) (a : Letter D W × Bool) : States k W :=
  (U ×ˢ (Finset.univ : Finset (Fin k → Fin D))).image fun x => advance x.1 a x.2

theorem mem_step {U : States k W} {a : Letter D W × Bool} {q : Board k W} :
    q ∈ step U a ↔ ∃ p ∈ U, ∃ z : Fin k → Fin D, advance p a z = q := by
  simp only [step,Finset.mem_image,Prod.exists,Finset.mem_product,Finset.mem_univ,and_true]
  grind

variable {I : Type} [DecidableEq I] {S : Finset I} {u : Tape I D W}

def flags (S : Finset I) (u : Tape I D W) : List (Letter D W × Bool) :=
  u.map fun a => (a.2,decide (a.1 ∈ S))

omit [DecidableEq I] in
theorem run_same (u : Tape I D W) {x y : I → Fin D}
    (h : ∀ i ∈ axes u, x i = y i) (q : Option (Fin W)) :
    run u x q = run u y q := by
  induction u generalizing q with
  | nil => rfl
  | cons a u ih =>
    have he := h a.1 List.mem_cons_self
    simp only [run,List.foldl_cons,he]
    exact ih (fun i hi => h i (List.mem_cons_of_mem _ hi)) _

theorem branch (u : Tape I D W) (S : Finset I) (U : States k W) {p : Board k W}
    (hp : p ∈ U) (z : I → Fin k → Fin D) :
    (fun a b => run u (pick S z a b) (p a b)) ∈ (flags S u).foldl step U := by
  induction u generalizing U p with
  | nil => exact hp
  | cons a u ih =>
    rw [flags,List.map_cons,List.foldl_cons]
    let q := advance p (a.2,decide (a.1 ∈ S)) (z a.1)
    have hq : q ∈ step U (a.2,decide (a.1 ∈ S)) := mem_step.mpr ⟨p,hp,z a.1,rfl⟩
    have e (i j : Fin k) : run (a::u) (pick S z i j) (p i j) =
        run u (pick S z i j) (q i j) := by
      simp [run,q,advance,pick]
    simp only [e]
    exact ih _ hq

/-- Values outside the tape are supplied only after obtaining a start
board. This order of quantification also covers an empty alphabet. -/
theorem unbranch (u : Tape I D W) (hn : (axes u).Nodup)
    {U : States k W} {q : Board k W} (hq : q ∈ (flags S u).foldl step U) :
    ∃ p ∈ U, ∀ _ : (∀ i, i ∉ axes u → Fin k → Fin D),
      ∃ z : I → Fin k → Fin D, ∀ i j, q i j = run u (pick S z i j) (p i j) := by
  induction u generalizing U with
  | nil => exact ⟨q,hq,fun f => ⟨fun i => f i List.not_mem_nil,fun _ _ => rfl⟩⟩
  | cons a u ih =>
    obtain ⟨ha,hu⟩ := List.nodup_cons.mp hn
    rw [flags,List.map_cons,List.foldl_cons] at hq
    obtain ⟨r,hr,hz⟩ := ih hu hq
    obtain ⟨p,hp,x,rfl⟩ := mem_step.mp hr
    obtain ⟨z,he⟩ := hz (fun _ _ => x)
    refine ⟨p,hp,fun _ => ⟨Function.update z a.1 x,fun i j => ?_⟩⟩
    rw [he]
    have e : (advance p (a.2,decide (a.1 ∈ S)) x) i j =
        (p i j).bind (a.2 (pick S (Function.update z a.1 x) i j a.1)) := by
      simp [advance,pick]
    rw [e]
    apply run_same u
    intro y hy
    have hne : y ≠ a.1 := by rintro rfl; exact ha hy
    simp [pick,Function.update_of_ne hne]

theorem states_iff [NeZero W] (u : Tape I D W) (hn : (axes u).Nodup)
    (hall : ∀ i, i ∈ axes u) (S : Finset I) (q : Board k W) :
    q ∈ (flags S u).foldl step (initial k W) ↔
      ∃ z : I → Fin k → Fin D, ∀ i j, q i j = run u (pick S z i j) (some 0) := by
  constructor
  · intro hq
    obtain ⟨p,hp,hz⟩ := unbranch u hn hq
    rw [initial,Finset.mem_singleton] at hp
    rw [hp] at hz
    exact hz (fun i hi => False.elim (hi (hall i)))
  rintro ⟨z,hz⟩
  have he : q = (fun i j => run u (pick S z i j) (some 0)) := funext fun i => funext (hz i)
  rw [he]
  exact branch u S _ (p := fun _ _ => some 0) (Finset.mem_singleton_self _) z

end TTOrder.Fixed
