module

public import TTOrder.Cost.Partial.Action

/-! Retained rows span all reachable products for the prescribed
outside grid. The size guard is checked on reachable states only. -/

@[expose] public section
namespace TTOrder.Partial

open Oracle RawBasis Encoding Height
variable {K I : Type} [Field K] [DecidableEq I] {n : I → ℕ}
  {w : List I} {p q j N : ℕ} {S : Finset K} {P : K → Prop} {guard : Rows K → Rows K}

def path (L R : Finset I) :
    {w : List I} → {p : ℕ} → Train K n w p → List (Layer K)
  | _,_,.nil => []
  | _,_,.cons (i := i) G C => (Flat.block G,flags L R i) :: path L R C

structure Captures (S : Finset K) (j : ℕ) (C : Train K n w p) (L R : Finset I) (A : Rows K) : Prop where
  actual : ∀ v ∈ A, ∃ u : Plan K n j, state j p v = bundle C u ∧
    ∀ i ∈ w, u i ∈ menu n j L R S i
  detects : ∀ g : LiftState K j p →ₗ[K] K, (∀ v ∈ A, g (state j p v) = 0) →
    ∀ u : Plan K n j, (∀ i ∈ w, u i ∈ menu n j L R S i) → g (bundle C u) = 0

theorem advance (L R : Finset I) {i : I} (G : Core K (n i) p q)
    (C : Train K n w q) (hi : i ∉ w) (hd : 0 < n i) {A : Rows K}
    (h : Captures S j C L R A) :
    Captures S j (.cons G C) L R (Partial.step S j (Flat.block G,flags L R i) A) := by
  constructor
  · intro v hv
    obtain ⟨z,hz,hm⟩ := List.mem_flatMap.mp (selected _ _ hv)
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hm
    obtain ⟨u,hu,hc⟩ := h.actual a ha
    let t := spec (n i) j (flags L R i) z
    have ht : t ∈ menu n j L R S i := (chosen _ _ i hd _).mpr ⟨z,hz,rfl⟩
    have he (k) (hk : k ∈ w) : Function.update u i t k = u k :=
      Function.update_of_ne (by rintro rfl; contradiction) _ _
    refine ⟨Function.update u i t,?_,?_⟩
    · rw [Partial.push_eq,hu,bundle_cons,bundle_agree C _ _ he,Function.update_self]
    · intro k hk
      rcases List.mem_cons.mp hk with rfl|hk
      · rw [Function.update_self]; exact ht
      rw [he k hk]; exact hc k hk
  · intro g hz u hu
    obtain ⟨z,hz',he⟩ := (chosen L R i hd _).mp (hu i List.mem_cons_self)
    rw [bundle_cons]
    apply h.detects (g.comp (shift G (u i))) _ u (fun a ha => hu a (List.mem_cons_of_mem _ ha))
    intro a ha
    rw [LinearMap.comp_apply,← he,← Partial.push_eq]
    exact RawBasis.linear _ g hz _ (List.mem_flatMap.mpr ⟨z,hz',List.mem_map.mpr ⟨a,ha,rfl⟩⟩)

def FitsSize (P : K → Prop) (S : Finset K) (j : ℕ) (L R : Finset I) :
    {w : List I} → {p : ℕ} → Train K n w p → Prop
  | _,_,.nil => True
  | _,_,.cons (i := i) (v := v) G C => FitsSize P S j L R C ∧
      ∀ u : Plan K n j, (∀ k ∈ i::v, u k ∈ menu n j L R S k) →
        ∀ x, P (bundle (.cons G C) u x)

theorem captures (L R : Finset I) (C : Train K n w p) (hn : w.Nodup)
    (hd : ∀ i, 0 < n i) (hs : FitsSize P S j L R C)
    (hw : ∀ t ≤ w.length, C.bond t ≤ N)
    (hg : Preserves P j N guard) :
    Captures S j C L R (Partial.sweep S j guard (path L R C)) := by
  induction C with
  | nil =>
    have e : state j 1 ((keys j 1).map (fun _ => (1 : K))) = 1 := funext fun x => tabulate _ x
    simp only [path,Partial.sweep,List.foldr_nil,unitRows]
    constructor
    · intro v hv
      obtain rfl := List.mem_singleton.mp hv
      exact ⟨0,by rw [bundle_nil,e],by simp⟩
    · intro g h u _
      rw [bundle_nil,← e]
      exact h _ (List.mem_singleton_self _)
  | @cons i w p q G C ih =>
    obtain ⟨hi,hn⟩ := List.nodup_cons.mp hn
    rw [FitsSize] at hs
    have hx := ih hn hs.1 (fun t ht => hw (t+1) (Nat.succ_le_succ ht))
    let A := Partial.sweep S j guard (path L R C)
    let B := Partial.step S j (Flat.block G,flags L R i) A
    have hB : Captures S j (.cons G C) L R B := advance L R G C hi (hd i) hx
    have cap : (keys j p).length ≤ maxRank j N := by
      rw [keys_size,maxRank]
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (hw 0 (Nat.zero_le _)) _)
    have hmap (v : List K) (hv : v ∈ B) : ∃ f : Key j → K, v = (keys j p).map f := by
      obtain ⟨z,_,h⟩ := List.mem_flatMap.mp (selected _ _ hv)
      obtain ⟨a,_,rfl⟩ := List.mem_map.mp h
      exact ⟨_,rfl⟩
    have hb : guard B = B := by
      apply hg B ((RawBasis.count _ _).trans cap)
      · intro v hv
        obtain ⟨f,rfl⟩ := hmap v hv
        simpa using cap
      · intro v hv x hx
        obtain ⟨u,hu,hm⟩ := hB.actual v hv
        obtain ⟨f,rfl⟩ := hmap v hv
        obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hx
        obtain ⟨y,rfl⟩ := (keys_mem _).mp ha
        rw [← tabulate f y,hu]
        exact hs.2 u hm y
    change Captures S j _ L R (guard B)
    rw [hb]
    exact hB

end TTOrder.Partial
