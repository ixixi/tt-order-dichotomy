module

public import TTOrder.Clock.Decode.Crossings

/-! Alternating demands force advances. At every intermediate time the
position is outside the separator, so the bin stays fixed throughout. -/

@[expose] public section
namespace TTOrder.Decode

variable {I : Instance} {K : Type} [Field K] {w : List (Axis I)} {i j : Item I}
  {t u : ℕ}

structure Directed (K : Type) [Field K] (w : List (Axis I)) : Prop where
  walk : Walk (cutRank (gadget K I)) 5 ∅ Finset.univ w
  oriented : ∀ t ≤ w.length, CentralCut (cutAt ∅ w t) → Oriented (cutAt ∅ w t) false

theorem directed_of_fits (h : Valid3P I) {b : ℕ} (hl : 1 ≤ b) (hu : b ≤ 5)
    (hw : Fits (gadget K I) b w) :
    ∃ v, Directed K v ∧ Walk (cutRank (gadget K I)) b ∅ Finset.univ v := by
  have hw' := (walk_univ_iff _ hl).mpr hw
  have hw₅ : Fits (gadget K I) 5 w :=
    ⟨hw.1, hw.2.1, fun t ht ht' => (hw.2.2 t ht ht').trans hu⟩
  obtain ⟨v, hv, hf, ho⟩ := orient_start h hw₅
  refine ⟨v, ⟨(walk_univ_iff _ (by decide)).mpr hf, ho⟩, ?_⟩
  rcases hv with rfl | rfl
  · exact hw'
  · simpa using walk_reverse hw' (cutRank_compl (gadget K I))

theorem Directed.forced (d : Directed K w) (h : Valid3P I) (ht : t ≤ w.length)
    (ha : Active (cutAt ∅ w t) i) : Forced K (cutAt ∅ w t) i :=
  ha.forced h (d.oriented _ ht ha.central) (d.walk.2.2.2 _ ht)

/-- This count is defined even in gaps when the clock might not be a prefix. -/
def position (w : List (Axis I)) (t : ℕ) : ℕ := count (cutAt ∅ w t) (clock I)

theorem position_mono (w : List (Axis I)) (htu : t ≤ u) : position w t ≤ position w u :=
  count_mono _ (prefix_mono htu)

theorem bin_lt (h : Valid3P I) (w : List (Axis I)) (t : ℕ) :
    position w t / clockPeriod I.B < I.m := by
  apply (Nat.div_lt_iff_lt_mul (by unfold clockPeriod; omega)).mpr
  have hs := clockSteps_succ h
  have hn := clockSteps_ge h
  have hc := count_compl (cutAt ∅ w t) (clock I)
  unfold position
  omega

theorem advance_same_bin {p q B : ℕ} (hs : p % clockPeriod B ≤ 2 * B)
    (hl : p ≤ q) (hu : q ≤ p + 1) : q / clockPeriod B = p / clockPeriod B := by
  have he := Nat.div_add_mod' p (clockPeriod B)
  apply Nat.div_eq_of_lt_le
  · omega
  · rw [Nat.succ_mul]
    have : clockPeriod B = 2 * B + 2 := rfl
    omega

theorem Directed.same_bin (d : Directed K w) (h : Valid3P I) (htu : t ≤ u)
    (hu : u ≤ w.length) (ha : Active (cutAt ∅ w t) i) (hb : Active (cutAt ∅ w u) i) :
    position w u / clockPeriod I.B = position w t / clockPeriod I.B := by
  induction u, htu using Nat.le_induction with
  | base => rfl
  | succ u htu ih =>
    have ha' := ha.between hb htu (Nat.le_succ u)
    have hu' : u < w.length := hu
    have hs := (d.forced h hu'.le ha').outside
    exact (advance_same_bin hs (position_mono w (Nat.le_succ u)) (count_succ clock_inj hu')).trans
      (ih hu'.le ha')

def Demand (w : List (Axis I)) (i : Item I) (r t : ℕ) : Prop :=
  t ≤ w.length ∧ count (cutAt ∅ w t) (item i) = 9 + 2 * r

theorem Directed.demand (d : Directed K w) (i : Item I) {r : ℕ} (hr : r ≤ 2 * I.a i) :
    ∃ t, Demand w i r t := by
  have hw : w.toFinset = Finset.univ := by simpa using d.walk.2.2.1
  exact exists_count (item_inj i) hw (by omega)

theorem Demand.active {r : ℕ} (ht : Demand w i r t) (hr : r ≤ 2 * I.a i) :
    Active (cutAt ∅ w t) i := by
  unfold Active
  have := ht.2
  omega

theorem Directed.advances (d : Directed K w) (h : Valid3P I) (i : Item I)
    {r : ℕ} (hr : r ≤ 2 * I.a i) :
    ∃ t u, Demand w i 0 t ∧ Demand w i r u ∧ t ≤ u ∧ position w t + r ≤ position w u := by
  induction r with
  | zero =>
    obtain ⟨t, ht⟩ := d.demand i hr
    exact ⟨t, t, ht, ht, le_rfl, le_rfl⟩
  | succ r ih =>
    have hr' : r ≤ 2 * I.a i := by omega
    obtain ⟨t, u, ht, hu, htu, hp⟩ := ih hr'
    obtain ⟨v, hv⟩ := d.demand i hr
    have huv : u < v := count_time_lt (f := item i) (by rw [hu.2, hv.2]; omega)
    have pu : position w u % 2 = r % 2 :=
      (d.forced h hu.1 (hu.active hr')).parity hr' hu.2
    have pv : position w v % 2 = (r + 1) % 2 :=
      (d.forced h hv.1 (hv.active hr)).parity hr hv.2
    have hm := position_mono w huv.le
    exact ⟨t, v, ht, hv, htu.trans huv.le, by omega⟩

/-- The two times delimit the closed interval of demands of one item. -/
structure Run (w : List (Axis I)) (i : Item I) where
  first : ℕ
  last : ℕ
  start : Demand w i 0 first
  stop : Demand w i (2 * I.a i) last
  ordered : first ≤ last
  length : position w first + 2 * I.a i ≤ position w last

theorem Directed.has_run (d : Directed K w) (h : Valid3P I) (i : Item I) :
    Nonempty (Run w i) := by
  obtain ⟨t, u, ht, hu, htu, hp⟩ := d.advances h i le_rfl
  exact ⟨⟨t, u, ht, hu, htu, hp⟩⟩

def Run.bin (r : Run w i) (h : Valid3P I) : Bin I :=
  ⟨position w r.first / clockPeriod I.B, bin_lt h _ _⟩

theorem Run.before (r : Run w i) (s : Run w j) (d : Directed K w) (h : Valid3P I)
    (hne : i ≠ j) (hle : r.first ≤ s.first) : r.last < s.first := by
  by_contra! hu
  have ha := (r.start.active (Nat.zero_le _)).between (r.stop.active le_rfl) hle hu
  have hf := d.forced h s.start.1 (s.start.active (Nat.zero_le _))
  exact hne (hf.exclusive _ ha)

theorem Run.bounds (r : Run w i) (d : Directed K w) (h : Valid3P I) :
    (r.bin h).val * clockPeriod I.B ≤ position w r.first ∧
    position w r.last ≤ (r.bin h).val * clockPeriod I.B + 2 * I.B := by
  have ha := r.start.active (Nat.zero_le _)
  have hb := r.stop.active le_rfl
  have he := d.same_bin h r.ordered r.stop.1 ha hb
  have ho : position w r.last % clockPeriod I.B ≤ 2 * I.B := (d.forced h r.stop.1 hb).outside
  have h₁ := Nat.div_add_mod' (position w r.first) (clockPeriod I.B)
  have h₂ := Nat.div_add_mod' (position w r.last) (clockPeriod I.B)
  rw [he] at h₂
  simp only [Run.bin]
  constructor <;> omega

end TTOrder.Decode
