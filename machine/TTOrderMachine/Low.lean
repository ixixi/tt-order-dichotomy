module

public import TTOrderMachine.LowTime
public import TTOrderMachine.FlatBook
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat

/-! From compressed bits to an order and a train of minimum positive
bonds in that order, at widths two and three. -/

@[expose] public section
namespace TTOrder.Low
open Queue Encoding RawBasis Cslib.Encoding Turing.MultiTapeTM ComputableInPolyTime

variable {K F : Type} [Field K] [Field F] {c : Code K} {r : Reader c}
    {φ : K →+* F} {e : K ↪ Encoding.Bits} {b d : ℕ}

def view (d : ℕ) : View (Fin d) :=
  ⟨⟨Fin.val,Fin.val_injective⟩,List.finRange d,List.nodup_finRange _,List.mem_finRange⟩

theorem key_eq (S : Finset (Fin d)) : (view d).key S = Grouping.axes S := by
  unfold Grouping.axes
  rw [← Fixed.range_pos d]
  symm
  refine FlatBook.key_filter (view d) (fun j => decide (j ∈ S.image Fin.val)) S ?_
  intro i
  change decide (i.val ∈ S.image Fin.val) = true ↔ _
  simp [Fin.val_injective.eq_iff]

def ask (p : Partial.Probe r φ) (s : Encoding.Bits) (l t : Word) := p.scan 5 (s,l,t)

theorem ask_ok (p : Partial.Probe r φ) {s : Encoding.Bits} {u : Input K}
    (hu : Input.decode r s = some u) :
    FlatBook.Accurate (view u.d) (fun x => φ (u.eval x)) (ask p s) := by
  intro S R hd
  rw [ask,key_eq,key_eq,p.scan_eq hu _ _ (by simpa [Grouping.side_axes] using hd) le_rfl,
    Grouping.side_axes,Grouping.side_axes]

variable [DecidableEq K]

def ground (t : RawBasis.Test r b e) (s : Encoding.Bits) :=
  List.range (Parsing.candidate t.letter s).length

theorem fast (t : RawBasis.Test r b e) (p : Partial.Probe r φ) :
    FlatBook.Fast encBits (ground t) (ask p) :=
  ⟨range.comp ((length_list _).comp (Parsing.candidate_time t.fast)),p.scan_time 5⟩

theorem ground_eq (t : RawBasis.Test r b e) {s : Encoding.Bits} {u : Input K}
    (hu : Input.decode r s = some u) : ground t s = (view u.d).ground := by
  simp only [ground,(decoded t hu).2,Flat.length,List.length_finRange]
  exact (Fixed.range_pos u.d).symm

def read (t : RawBasis.Test r b e) (p : Partial.Probe r φ) (s : Encoding.Bits) :=
  FlatBook.cut (ground t s) (ask p s)

theorem read_ok (t : RawBasis.Test r b e) (p : Partial.Probe r φ) {s : Encoding.Bits} {u : Input K}
    (hu : Input.decode r s = some u) :
    Accurate (view u.d) (fun x => φ (u.eval x)) (read t p s) := by
  intro U
  rw [read,ground_eq t hu]
  exact (ask_ok p hu).cut_key U

theorem read_time (t : RawBasis.Test r b e) (p : Partial.Probe r φ) : Fast encBits (read t p) :=
  ((fast t p).pull (fst encBits encWord)).cut_time (snd _ _)

theorem search_two (t : RawBasis.Test r 2 e) (p : Partial.Probe r φ) : FlatBuild.Searchable r 2 := by
  have hz := (p.time 1).comp ((id' (encIn := encBits)).prod (const ([],[])))
  have hg := (fast t p).axes
  refine ⟨_,ite' hz hg ((read_time t p).direct_time hg),?_⟩
  rintro s ⟨u,hs,hw⟩
  refine ⟨u,hs,?_⟩
  change ∃ w, w.map Fin.val = (if p.lower 1 (s,[],[]) then ground t s
    else direct (ground t s) (read t p s)) ∧ Fits u.eval 2 w
  rw [ground_eq t hs]
  split
  · next h =>
      refine ⟨List.finRange _,rfl,(fits_map φ _ _ _).mp ?_⟩
      rw [(Grouping.zero_iff p hs).mp h]
      exact ⟨List.nodup_finRange _,List.toFinset_finRange _,fun _ _ _ =>
        (cutRank_zero _).trans_le (Nat.zero_le _)⟩
  · next h =>
      obtain ⟨w,he,hf⟩ := (read_ok t p hs).two (mt (Grouping.zero_iff p hs).mpr h)
        ((hasOrder_map _ _ _).mpr hw)
      exact ⟨w,he,(fits_map φ _ _ _).mp hf⟩

variable [Infinite F]

theorem search_three (t : RawBasis.Test r 3 e) (p : Partial.Probe r φ) : FlatBuild.Searchable r 3 := by
  apply Grouping.searchable p t (by decide)
  have hs := fst encBits encWord
  refine ⟨_,((read_time t p).pull hs).choose_time ((fast t p).axes.comp hs) (snd _ _),?_⟩
  intro s u hu T ht C hc hr
  change ∃ w, Walk _ _ _ _ w ∧ w.map Fin.val = choose (ground t s) (read t p s) (Grouping.axes C)
  rw [ground_eq t hu,← key_eq]
  exact (read_ok t p hu).three ht hc hr

open FlatBuild

theorem rational_two : Solvable ratReader 2 :=
  solves (builderQ 2) (by decide) (search_two (testQ 2) (Partial.rational (RingHom.id ℚ)))

theorem finite_two [Fintype K] (r : Reader c) : Solvable r 2 := by
  obtain ⟨F,_,_,φ,⟨p⟩⟩ := Partial.probes_finite r
  exact solves (builderF r 2) (by decide) (search_two (testF r 2) p)

theorem rational_three : Solvable ratReader 3 :=
  solves (builderQ 3) (by decide) (search_three (testQ 3) (Partial.rational (RingHom.id ℚ)))

theorem finite_three [Fintype K] (r : Reader c) : Solvable r 3 := by
  obtain ⟨F,_,_,φ,⟨p⟩⟩ := Partial.probes_finite r
  exact solves (builderF r 3) (by decide) (search_three (testF r 3) p)

end TTOrder.Low
