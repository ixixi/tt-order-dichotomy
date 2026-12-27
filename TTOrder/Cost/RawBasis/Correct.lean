module

public import TTOrder.Cost.RawBasis.Scan

/-! The retained vectors are actual reachable states. Testing a linear
functional on them suffices for testing every assignment. -/

@[expose] public section
namespace TTOrder.RawBasis

open Local Oracle Fixed Encoding Height
variable {K I : Type} [Field K] [DecidableEq I] {n : I → ℕ}
  {w : List I} {p q j N : ℕ} {P : K → Prop} {guard : Rows K → Rows K}

def Preserves (P : K → Prop) (j N : ℕ) (guard : Rows K → Rows K) : Prop :=
  ∀ A, A.length ≤ maxRank j N → (∀ v ∈ A, v.length ≤ maxRank j N) →
    (∀ v ∈ A, ∀ x ∈ v, P x) → guard A = A

def track (S : Finset I) :
    {w : List I} → {p : ℕ} → Train K n w p → List (Tile K)
  | _,_,.nil => []
  | _,_,.cons (i := i) G C => (Flat.block G,decide (i ∈ S)) :: track S C

structure Generates (j : ℕ) (C : Train K n w p) (S : Finset I) (A : Rows K) : Prop where
  actual : ∀ v ∈ A, ∃ u : Choices n j, state j p v = point C S u
  detects : ∀ g : LiftState K j p →ₗ[K] K, (∀ v ∈ A, g (state j p v) = 0) →
    ∀ u : Choices n j, g (point C S u) = 0

theorem linear (A : Rows K) (g : LiftState K j p →ₗ[K] K)
    (hz : ∀ v ∈ select A (keys j p).length, g (state j p v) = 0) :
    ∀ v ∈ A, g (state j p v) = 0 := by
  have h : space (select A (keys j p).length) (keys j p).length ≤
      LinearMap.ker (g.comp (project K j p)) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨v,hv,rfl⟩
    exact hz v hv
  intro v hv
  exact h (spans A _ (mem_space _ _ hv))

theorem extend_eq (A : Rows K) {i : I} (G : Core K (n i) p q) (S : Finset I) (v : List K) :
    v ∈ extend j (Flat.block G,decide (i ∈ S)) A ↔
    ∃ z : Fin j → Fin (n i), ∃ a ∈ A, push j (Flat.block G) (decide (i ∈ S)) (key z) a = v := by
  simp only [extend,List.mem_flatMap,List.mem_map,mem_tuples,show (Flat.block G).1 = n i from rfl]
  exact ⟨by rintro ⟨_,⟨z,rfl⟩,a,ha,e⟩; exact ⟨z,a,ha,e⟩,
    by rintro ⟨z,a,ha,e⟩; exact ⟨_,⟨z,rfl⟩,a,ha,e⟩⟩

theorem generates_step (S : Finset I) {i : I} (G : Core K (n i) p q)
    (C : Train K n w q) (hi : i ∉ w) {A : Rows K} (h : Generates j C S A) :
    Generates j (.cons G C) S (step j (Flat.block G,decide (i ∈ S)) A) := by
  constructor
  · intro v hv
    obtain ⟨z,a,ha,rfl⟩ := (extend_eq A G S v).mp (selected _ _ hv)
    obtain ⟨u,hu⟩ := h.actual a ha
    refine ⟨Function.update u i z,?_⟩
    rw [push_eq,hu,point_cons,point_update C S u hi,Function.update_self]
  · intro g hz u
    rw [point_cons]
    apply h.detects (g.comp (move G (decide (i ∈ S)) (u i))) _ u
    intro a ha
    rw [LinearMap.comp_apply,← push_eq]
    exact linear _ g hz _ ((extend_eq A G S _).mpr ⟨u i,a,ha,rfl⟩)

theorem generates (S : Finset I) (C : Train K n w p) (hn : w.Nodup)
    (u₀ : Choices n j) (hs : Throughout P S j C) (hw : ∀ t ≤ w.length, C.bond t ≤ N)
    (hg : Preserves P j N guard) : Generates j C S (scan j guard (track S C)) := by
  induction C with
  | nil =>
    have e : state j 1 ((keys j 1).map (fun _ => (1 : K))) = 1 := funext fun x => tabulate _ x
    simp only [track,scan,List.foldr_nil,unitRows]
    constructor
    · intro v hv
      obtain rfl := List.mem_singleton.mp hv
      exact ⟨u₀,by rw [point_nil,e]⟩
    · intro g h u
      rw [point_nil,← e]
      exact h _ (List.mem_singleton_self _)
  | @cons i w p q G C ih =>
    rw [Throughout] at hs
    obtain ⟨hi,hn⟩ := List.nodup_cons.mp hn
    have hx := ih hn hs.2 (fun t ht => hw (t+1) (Nat.succ_le_succ ht))
    let A := scan j guard (track S C)
    let B := step j (Flat.block G,decide (i ∈ S)) A
    have hB : Generates j (.cons G C) S B := generates_step S G C hi hx
    have cap : (keys j p).length ≤ maxRank j N := by
      rw [keys_size,maxRank]
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (hw 0 (Nat.zero_le _)) _)
    have hmap (v : List K) (hv : v ∈ B) : ∃ f : Key j → K, v = (keys j p).map f := by
      obtain ⟨z,a,_,rfl⟩ := (extend_eq A G S v).mp (selected _ _ hv)
      exact ⟨_,rfl⟩
    have hb : guard B = B := by
      apply hg B ((count _ _).trans cap)
      · intro v hv
        obtain ⟨f,rfl⟩ := hmap v hv
        simpa using cap
      · intro v hv x hx
        obtain ⟨u,hu⟩ := hB.actual v hv
        obtain ⟨f,rfl⟩ := hmap v hv
        obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hx
        obtain ⟨y,rfl⟩ := (keys_mem _).mp ha
        rw [← tabulate f y,hu]
        exact hs.1.1 u y
    change Generates j _ S (guard B)
    rw [hb]
    exact hB

end TTOrder.RawBasis
