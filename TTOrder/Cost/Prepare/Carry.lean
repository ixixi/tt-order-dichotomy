module

public import TTOrder.Cost.Prepare.Channels

/-! A single right-to-left sweep for all coefficients of a block.
Outside the block the choices may give equal rows, which the sweep
is free to discard. -/

@[expose] public section
namespace TTOrder.Prepare
open Finset Module Submodule

variable {K I : Type} [Field K] [DecidableEq K] {n : I → ℕ}
  {w : List I} {p q j : ℕ} (Z : Channels K n j)

def routeOps (j p m q : ℕ) := j*j*p * (q * (m*2+2))

def collect : {w : List I} → {p : ℕ} → Train K n w p → List (Vector K j p) × ℕ
  | _,_,.nil => ([fun _ => 1],0)
  | _,_,.cons (i := i) (s := p) (t := q) G C =>
    let v := collect C
    let y := batch Z (i := i) G v.1
    let r := shrink (columns j p) y
    (r.1,v.2 + (y.length * routeOps j p (n i) q + r.2))

theorem shrink_batch {i : I} (G : Fin (n i) → Matrix (Fin p) (Fin q) K)
    (l : List (Vector K j q)) (a : Fin (n i)) (x : Vector K j q)
    (hx : x ∈ span K {v | v ∈ l}) :
    route G (Z i a) x ∈ span K
      {v | v ∈ (shrink (columns j p) (batch Z (i := i) G l)).1} := by
  have hs := (shrink_spec (columns j p) (batch Z (i := i) G l)
    columns_full (columns_size _ _)).2.2.2
  induction hx using Submodule.span_induction with
  | mem y hy => exact hs _ ((mem_batch Z G l _).mpr ⟨a,y,hy,rfl⟩)
  | zero => simp
  | add b c _ _ hb hc => rw [map_add]; exact add_mem hb hc
  | smul r b _ hb => rw [map_smul]; exact smul_mem _ _ hb

theorem collect_span (C : Train K n w p) (x : Coord n) :
    carry Z C x ∈ span K {v | v ∈ (collect Z C).1} := by
  induction C with
  | nil =>
    apply subset_span
    change carry Z .nil x ∈ [fun _ => 1]
    simp [carry,Train.weighted,funext_iff]
  | cons G C ih =>
    rw [carry_cons]
    exact shrink_batch Z G _ _ _ ih

theorem collect_sound [DecidableEq I] (z : Coord n) (C : Train K n w p) (hn : w.Nodup) :
    ∀ v ∈ (collect Z C).1, ∃ x, v = carry Z C x := by
  induction C with
  | nil =>
    intro v hv
    obtain rfl := List.mem_singleton.mp hv
    exact ⟨z,by funext a; simp [carry,Train.weighted,Matrix.one_apply,Fin.eq_zero]⟩
  | @cons i w p q G C ih =>
    intro v hv
    obtain ⟨hi,hn⟩ := List.nodup_cons.mp hn
    have h := (shrink_spec (columns j p) (batch Z (i := i) G (collect Z C).1)
      columns_full (columns_size _ _)).1 hv
    obtain ⟨a,y,hy,rfl⟩ := (mem_batch Z G _ _).mp h
    obtain ⟨x,rfl⟩ := ih hn y hy
    refine ⟨Function.update x i a,?_⟩
    rw [carry_cons,Function.update_self,carry_congr Z C (x := Function.update x i a)
      (y := x) (fun b hb => Function.update_of_ne (by rintro rfl; contradiction) _ _)]

theorem collect_size (C : Train K n w p) :
    (collect Z C).1.length ≤ j*j*p+1 := by
  cases C with
  | nil => simp [collect]
  | @cons i w p q G C =>
    have h := (shrink_spec (columns j p) (batch Z (i := i) G (collect Z C).1)
      columns_full (columns_size _ _)).2.1
    simp only [Fintype.card_prod,Fintype.card_fin] at h
    exact h.trans (Nat.le_succ _)

def collectOps (j d D W : ℕ) :=
  let r := j*j*W
  let m := D*(r+1)
  d * (m * routeOps j W D W + Elimination.cost m r)

theorem collect_cost (C : Train K n w p) {W D : ℕ} (hw : ∀ i ≤ w.length, C.bond i ≤ W)
    (hd : ∀ i ∈ w, n i ≤ D) : (collect Z C).2 ≤ collectOps j w.length D W := by
  induction C with
  | nil => exact Nat.zero_le _
  | @cons i w p q G C ih =>
    have hw' (t : ℕ) (ht : t ≤ w.length) : C.bond t ≤ W :=
      hw (t+1) (Nat.succ_le_succ ht)
    have hp : p ≤ W := hw 0 (Nat.zero_le _)
    have hq : q ≤ W := by simpa [Train.bond] using hw' 0 (Nat.zero_le _)
    have hm : n i ≤ D := hd _ List.mem_cons_self
    have hb := (collect_size Z C).trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ hq) 1)
    let y := batch Z (i := i) G (collect Z C).1
    have hy : y.length ≤ D*(j*j*W+1) := by
      rw [show y.length = n i*(collect Z C).1.length by simp [y,batch,List.length_product]]
      exact Nat.mul_le_mul hm hb
    have he := (shrink_spec (columns j p) y columns_full (columns_size _ _)).2.2.1
    simp only [Fintype.card_prod,Fintype.card_fin] at he
    rw [collect,collectOps,List.length_cons,Nat.succ_mul]
    refine Nat.add_le_add (ih hw' (fun _ h => hd _ (List.mem_cons_of_mem _ h)))
      (Nat.add_le_add (Nat.mul_le_mul hy ?_) (he.trans ?_))
    · unfold routeOps; gcongr
    · unfold Elimination.cost; gcongr

end TTOrder.Prepare
