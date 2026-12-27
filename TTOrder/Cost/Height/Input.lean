module

public import TTOrder.Cost.Height.Sweep

/-! Bit bounds at every stage of the compressed rank oracle on a
decoded rational input. The threshold j is allowed to be arbitrary.
For fixed j the displayed bounds are polynomials in the input length. -/

@[expose] public section
namespace TTOrder.Height

open Encoding Oracle
variable {I : Type} {n : I → ℕ} {v w : List I} {p q j r N : ℕ}

/-- An actual suffix, including both the full train and the empty tail. -/
inductive Suffix (U : Train ℚ n v q) : {w : List I} → {p : ℕ} → Train ℚ n w p → Prop
  | refl : Suffix U U
  | cons {i : I} {p t : ℕ} {w : List I}
      (G : Core ℚ (n i) p t) {C : Train ℚ n w t} (h : Suffix U C) :
      Suffix U (Train.cons (i := i) G C)

theorem Suffix.bounds {U : Train ℚ n v q} {C : Train ℚ n w p}
    (h : Suffix U C) (hn : w.Nodup) (hw : ∀ t ≤ w.length, C.bond t ≤ N) :
    v.Nodup ∧ v.length ≤ w.length ∧ q ≤ N ∧
      payload (coefficients U) ≤ payload (coefficients C) := by
  induction h with
  | refl => exact ⟨hn,le_rfl,by simpa only [Train.bond] using hw 0 (Nat.zero_le _),le_rfl⟩
  | @cons i p t w G C _ ih =>
    obtain ⟨hv,hd,hq,hc⟩ := ih (List.nodup_cons.mp hn).2
      (fun a ha => hw (a+1) (Nat.succ_le_succ ha))
    rw [coefficients,payload_append]
    exact ⟨hv,hd.trans (Nat.le_succ _),hq,hc.trans (Nat.le_add_left _ _)⟩

variable {X : Input ℚ} {s : Bits}

theorem input_bounds (h : Input.decode ratReader s = some X) :
    payload (coefficients X.train) ≤ s.length := by
  rw [(Input.decode_iff ratReader).mp h,Input.write,encode,List.length_append]
  exact Nat.le_add_left _ _

theorem input_tensor (h : Input.decode ratReader s = some X) :
    let D := denom (coefficients X.train)
    0 < D ∧ D ≤ 2^s.length ∧ ∀ x, Cleared D (2*s.length) (X.eval x) := by
  have hh := input_bounds h
  exact ⟨denom_pos _,(denom_bound _).trans (Nat.pow_le_pow_right (by decide) hh),
    fun x => (run X.train x 0).mono (Nat.mul_le_mul_left _ hh)⟩

def maxRank (j N : ℕ) := j.factorial * N^j

def minorBits (j N : ℕ) :=
  let u := maxRank j N
  u*u + rowBits j N N * u

theorem rowBits_mono {m d : ℕ} (hm : m ≤ N) (hd : d ≤ N) :
    rowBits j m d ≤ rowBits j N N :=
  Nat.mul_le_mul_right _ (Nat.add_le_add (Nat.mul_le_mul_left _ hm) (Nat.mul_le_mul_left _ hd))

/-- All square minors of candidate rows at any suffix. The exponent of
the common denominator depends on the minor size, not on the rows or
the chosen columns. No restriction to surviving rows is needed. -/
theorem suffix_minor (h : Input.decode ratReader s = some X)
    {v : List (Fin X.d)} {U : Train ℚ X.n v q} (hu : Suffix U X.train)
    {L R : Finset (Fin X.d)} (x : Fin r → Row ℚ X.n j q)
    (hx : ∀ i, x i ∈ candidates (menu X.n j L R (grid j)) U)
    (a : Fin r → LiftIndex j q) (ha : Function.Injective a) :
    let N := s.length
    let D := (denom (coefficients U)^j)^r
    let z := (Matrix.of fun i k => (x i).1 (a k)).det
    r ≤ maxRank j N ∧ 0 < D ∧ D ≤ 2^(N*j*maxRank j N) ∧
    Cleared D (minorBits j N) z ∧
    (rationals.put z).length ≤ 2*minorBits j N + 2*(N*j*maxRank j N) + 11 := by
  obtain ⟨hd,_,_,hw,_⟩ := Input.read_bounds ratReader h
  obtain ⟨hn,hv,hq,hp⟩ := hu.bounds (List.nodup_finRange _) (fun k hk => (hw k hk).2)
  rw [List.length_finRange] at hv
  have hm := hp.trans (input_bounds h)
  have hr : r ≤ maxRank j s.length := by
    have hk := Fintype.card_le_of_injective a ha
    rw [Fintype.card_fin,lift_width] at hk
    exact hk.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hq _))
  have hp' := Nat.pow_pos (n := r) (Nat.pow_pos (n := j) (denom_pos (coefficients U)))
  have he : (denom (coefficients U)^j)^r ≤ 2^(s.length*j*maxRank j s.length) := by
    refine le_trans ?_ (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ hr))
    rw [pow_mul,pow_mul]
    exact Nat.pow_le_pow_left (Nat.pow_le_pow_left ((denom_bound _).trans
      (Nat.pow_le_pow_right (by decide) hm)) _) _
  have hc := (candidate_det U hn x hx a).mono
    (Nat.add_le_add (Nat.mul_le_mul hr hr)
      (Nat.mul_le_mul (rowBits_mono hm (hv.trans hd)) hr))
  exact ⟨hr,hp',he,hc,hc.word hp' he⟩

/-- Decision by rational probes together with bounds on the entire
collection of terminal signed determinants. -/
theorem threshold (h : Input.decode ratReader s = some X)
    {L R : Finset (Fin X.d)} (hd : Disjoint L R) (j : ℕ) :
    let A := menu X.n j L R (grid j)
    let N := s.length
    (j ≤ partialRank X.eval L R ↔ ∃ x ∈ sweep A X.train, readout ℚ j x.1 ≠ 0) ∧
      ∀ x ∈ sweep A X.train, (rationals.put (readout ℚ j x.1)).length ≤
        2*(j*j + rowBits j N N) + 2*(N*j) + 11 := by
  have hn := List.nodup_finRange X.d
  refine ⟨sweep_threshold X.train hn (List.toFinset_finRange _) hd
    (show j < (grid j).card by rw [grid_card]; omega),?_⟩
  intro x hx
  obtain ⟨hp,he,_⟩ := input_tensor h
  have hl : (List.finRange X.d).length ≤ s.length := by
    rw [List.length_finRange]
    exact (Input.read_bounds ratReader h).1
  have hc := (readout_size X.train hn hx).mono
    (Nat.add_le_add_left (rowBits_mono (input_bounds h) hl) _)
  apply hc.word (Nat.pow_pos hp)
  rw [pow_mul]
  exact Nat.pow_le_pow_left he _

end TTOrder.Height
