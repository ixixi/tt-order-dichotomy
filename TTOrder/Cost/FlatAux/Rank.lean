module

public import TTOrder.Cost.FlatAux.Index

/-! The same list sweep tests a cut on the extended axis type. A new
bit-length bound is computed from the assembled train at this stage. -/

@[expose] public section
namespace TTOrder.FlatAux
open Auxiliary Product Encoding
open Local Oracle RawBasis

variable {K F : Type} [Field K] [Field F] {d j m p q : ℕ} {n : Fin d → ℕ}
  {L R B : Finset (Fin d)} {z : FlatPivot.Raw K} {w : List (Fin d)}

abbrev Extended (K : Type) {d : ℕ} (n : Fin d → ℕ) :=
  Train K (size n) (Batch.word (List.finRange d)) 1

structure Ranker (K : Type) [Field K] where
  ask : Flat.Data K → Queue.Word → ℕ
  correct : ∀ {d W : ℕ} {n : Fin d → ℕ} (C : Extended K n), C.Bounded W →
    ∀ S, ask (Flat.data C) ((view d).key S) = min (cutRank C.eval S) 5

theorem size_pos (n : Fin d → ℕ) : ∀ i, 0 < size n i := by
  rintro (_|(_|i)) <;> simp [size]

omit [Field K] in
theorem bounds {W : ℕ} (c : Code K) (C : Extended K n) (hc : C.Bounded W) :
    C.Bounded (Flat.write c (Flat.data C)).length := by
  rw [Flat.write_data]
  exact (train_bounds c C (Batch.ordered (List.nodup_finRange _))
    (Batch.full (List.toFinset_finRange _)) (size_pos n) (fun t ht => (hc t ht).1)).2.2.2.1

theorem passes_iff [DecidableEq K] (C : Extended K n) (S : Finset (Axis (Fin d))) (b : ℕ)
    {N : ℕ} {P : K → Prop} {guard : Rows K → Rows K}
    (hs : Throughout P S (b+1) C) (hw : C.Bounded N)
    (hg : Preserves P (b+1) N guard) :
    passes (b+1) guard (Flat.data C) ((view d).key S) = true ↔ cutRank C.eval S ≤ b := by
  have h := generates _ C (Batch.ordered (List.nodup_finRange _)) (fun i _ => ⟨0,size_pos n i⟩)
    hs (fun t ht => (hw t ht).2) hg
  rw [passes,tiles,List.all_eq_true,Fixed.cutRank_le_iff]
  simp only [decide_eq_true_eq,score]
  constructor
  · intro hz u
    rw [← point_readout]
    exact h.detects _ hz u
  · intro hall v hv
    obtain ⟨u,e⟩ := h.actual _ hv
    rw [e,point_readout]
    exact hall u

def capped (test : ℕ → Bool) :=
  if test 0 then 0 else if test 1 then 1 else if test 2 then 2 else
  if test 3 then 3 else if test 4 then 4 else 5

theorem capped_eq (test : ℕ → Bool) (k : ℕ) (h : ∀ b, test b = true ↔ k ≤ b) :
    capped test = min k 5 := by
  simp only [capped,h]
  split_ifs <;> omega

def solve (a : Ranker K) (j : ℕ) (u : Flat.Data K) (l r b : Queue.Word)
    (z : FlatPivot.Raw K) (O : Output K) : Queue.Batch :=
  FlatHigh.solve (List.range (u.length+2)) (a.ask (build j u l r b z O))
    [u.length] (goal u.length b)

end TTOrder.FlatAux
