module

public import TTOrder.Cost.Oracle.Reduce

/-! A dense sweep of ordered columns, with arbitrary labels attached
to the input rows. A pivot stores its original row and label. The work
matrix retains its dimensions, even after a row has vanished. -/

@[expose] public section
namespace TTOrder.Elimination

abbrev Record (K X L : Type) := (X → K) × L
abbrev Work (K X L : Type) := (X → K) × Record K X L

variable {K X L : Type} [Field K] [DecidableEq K]

def start (v : Record K X L) : Work K X L := (v.1,v)

def choose (i : X) (W : List (Work K X L)) :=
  W.find? (fun v => decide (v.1 i ≠ 0))

theorem choose_none {i : X} {W : List (Work K X L)} (h : choose i W = none) :
    ∀ v ∈ W, v.1 i = 0 := by
  simpa only [choose,List.find?_eq_none,decide_eq_true_eq,not_not] using h

theorem choose_some {i : X} {W : List (Work K X L)} {u : Work K X L}
    (h : choose i W = some u) : u ∈ W ∧ u.1 i ≠ 0 :=
  ⟨List.mem_of_find?_eq_some h, by simpa only [decide_eq_true_eq] using List.find?_some h⟩

def clear (i : X) (u v : Work K X L) : Work K X L :=
  (v.1 - (v.1 i / u.1 i) • u.1, v.2)

omit [DecidableEq K] in
theorem clear_zero {i : X} {u : Work K X L} (h : u.1 i ≠ 0) (v : Work K X L) :
    (clear i u v).1 i = 0 := by
  change v.1 i - v.1 i / u.1 i * u.1 i = _
  rw [div_mul_cancel₀ _ h,sub_self]

/-- Cost of checking a column by a full pass and updating the dense
matrix when needed. Count one zero test per row plus one division,
multiplication and subtraction per cell of each update. -/
def scan [Fintype X] : List X → List (Work K X L) → List (Record K X L) × ℕ
  | [],_ => ([],0)
  | i::is,W =>
    match choose i W with
    | none =>
      let r := scan is W
      (r.1, W.length + r.2)
    | some u =>
      let r := scan is (W.map (clear i u))
      (u.2::r.1, W.length * (1 + 3*Fintype.card X) + r.2)

variable [Fintype X]

def select (cols : List X) (B : List (Record K X L)) :=
  scan cols (B.map start)

def cost (m k : ℕ) := k*(m*(1+3*k))

theorem scan_length (cols : List X) (W : List (Work K X L)) :
    (scan cols W).1.length ≤ cols.length ∧
    (scan cols W).2 ≤ cols.length * (W.length * (1 + 3*Fintype.card X)) := by
  induction cols generalizing W with
  | nil => simp [scan]
  | cons i cols ih =>
    rw [scan,List.length_cons,Nat.succ_mul cols.length,add_comm (cols.length*_)]
    cases h : choose i W with
    | none =>
      obtain ⟨hl,hc⟩ := ih W
      exact ⟨hl.trans (Nat.le_succ _),Nat.add_le_add (Nat.le_mul_of_pos_right _ (by omega)) hc⟩
    | some u =>
      obtain ⟨hl,hc⟩ := ih (W.map (clear i u))
      rw [List.length_map] at hc
      exact ⟨Nat.succ_le_succ hl,Nat.add_le_add_left hc _⟩

theorem scan_subset (cols : List X) (W : List (Work K X L)) :
    ∀ x ∈ (scan cols W).1, ∃ v ∈ W, v.2 = x := by
  induction cols generalizing W with
  | nil => simp [scan]
  | cons i cols ih =>
    rw [scan]
    cases h : choose i W with
    | none => exact ih W
    | some u =>
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact ⟨u,(choose_some h).1,rfl⟩
      obtain ⟨v,hv,he⟩ := ih _ x hx
      obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hv
      exact ⟨y,hy,he⟩

theorem scan_vanish (cols : List X) (W : List (Work K X L))
    (hc : ∀ i, i ∈ cols ∨ ∀ v ∈ W, v.1 i = 0)
    (g : (X → K) →ₗ[K] K) (ha : ∀ v ∈ W, g v.1 = g v.2.1)
    (hg : ∀ x ∈ (scan cols W).1, g x.1 = 0) :
    ∀ v ∈ W, g v.2.1 = 0 := by
  induction cols generalizing W with
  | nil =>
    intro v hv
    have h : v.1 = 0 := funext fun i => ((hc i).resolve_left (List.not_mem_nil)) v hv
    rw [← ha v hv,h,map_zero]
  | cons i cols ih =>
    rw [scan] at hg
    cases h : choose i W with
    | none =>
      rw [h] at hg
      refine ih W (fun k => ?_) ha hg
      rcases hc k with hk|hk
      · rcases List.mem_cons.mp hk with rfl|hk
        · exact .inr (choose_none h)
        exact .inl hk
      exact .inr hk
    | some u =>
      rw [h] at hg
      obtain ⟨hu,hn⟩ := choose_some h
      have he : g u.1 = 0 := (ha _ hu).trans (hg _ List.mem_cons_self)
      have h' (k) : k ∈ cols ∨ ∀ v ∈ W.map (clear i u), v.1 k = 0 := by
        rcases hc k with hk|hk
        · rcases List.mem_cons.mp hk with rfl|hk
          · right
            intro v hv
            obtain ⟨y,_,rfl⟩ := List.mem_map.mp hv
            exact clear_zero hn y
          exact .inl hk
        right
        intro v hv
        obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hv
        simp [clear,hk _ hy,hk _ hu]
      have ha' (v) (hv : v ∈ W.map (clear i u)) : g v.1 = g v.2.1 := by
        obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hv
        simp [clear,he,ha _ hy]
      intro v hv
      exact ih _ h' ha' (fun x hx => hg x (List.mem_cons_of_mem _ hx))
        (clear i u v) (List.mem_map.mpr ⟨v,hv,rfl⟩)

/-- The selected rows have the three properties required by the
threshold oracle, for any enumeration of the candidates. -/
theorem selection (cols : List X) (B : List (Record K X L))
    (hall : ∀ i, i ∈ cols) (hlen : cols.length = Fintype.card X) :
    let R := select cols B
    (∀ x ∈ R.1, x ∈ B) ∧ R.1.length ≤ Fintype.card X ∧
      R.2 ≤ cost B.length (Fintype.card X) ∧
      ∀ g : (X → K) →ₗ[K] K, (∀ a ∈ R.1, g a.1 = 0) → ∀ x ∈ B, g x.1 = 0 := by
  obtain ⟨hl,hc⟩ := scan_length cols (B.map start)
  rw [hlen,List.length_map] at hc
  refine ⟨?_,hl.trans_eq hlen,hc,?_⟩
  · intro x hx
    obtain ⟨v,hv,he⟩ := scan_subset cols (B.map start) x hx
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hv
    exact he ▸ hy
  intro g hg x hx
  have ha (v) (hv : v ∈ B.map start) : g v.1 = g v.2.1 := by
    obtain ⟨y,_,rfl⟩ := List.mem_map.mp hv
    rfl
  exact scan_vanish cols _ (fun i => .inl (hall i)) g ha hg (start x)
    (List.mem_map.mpr ⟨x,hx,rfl⟩)

end TTOrder.Elimination
