module

public import TTOrder.Cost.FlatChannels.Basic

/-! Selection preserves all reachable channel vectors in the span.
Choosing original rows also bounds the height of every stored entry. -/

@[expose] public section
namespace TTOrder.FlatChannels

open RawBasis Encoding Height Submodule
open Prepare (Channels carry carry_cons carry_congr route)

variable {K : Type} [Field K] {j p q d N : ℕ} {n : Fin d → ℕ} {w : List (Fin d)}
  {L R B : Finset (Fin d)} {z : FlatPivot.Raw K} {P : K → Prop} {guard : Rows K → Rows K}

def path (L R B : Finset (Fin d)) (z : FlatPivot.Raw K) :
    {w : List (Fin d)} → {p : ℕ} → Train K n w p → List (Layer K)
  | _,_,.nil => []
  | _,_,.cons (i := i) G C =>
    (Flat.block G,Partial.flags L R i,decide (i ∈ B),z.getD i.val default) :: path L R B z C

def channels (n : Fin d → ℕ) (j : ℕ) (L R B : Finset (Fin d))
    (z : FlatPivot.Raw K) : Channels K n j :=
  fun i x a k => probe j (Partial.flags L R i) (decide (i ∈ B)) (z.getD i.val default)
    x.val a.1.val a.2.val k.val

structure Captures (Z : Channels K n j) (C : Train K n w p) (A : Rows K) : Prop where
  actual : ∀ v ∈ A, ∃ x, state j p v = carry Z C x
  spans : ∀ x, carry Z C x ∈ span K (state j p '' {v | v ∈ A})

theorem linear (A : Rows K) (v : List K) (hv : v ∈ A) :
    state j p v ∈ span K (state j p '' {u | u ∈ select A (keys j p).length}) := by
  have h := RawBasis.spans _ (keys j p).length (mem_space _ _ hv)
  have hm : state j p v ∈
      (RawBasis.space (select A (keys j p).length) (keys j p).length).map (project K j p) :=
    mem_map_of_mem h
  rw [RawBasis.space,map_span,Set.image_image] at hm
  exact hm

theorem advance {i : Fin d} (G : Core K (n i) p q) (C : Train K n w q)
    (hi : i ∉ w) {A : Rows K}
    (h : Captures (channels n j L R B z) C A) :
    Captures (channels n j L R B z) (.cons G C)
      (step j (Flat.block G,Partial.flags L R i,decide (i ∈ B),z.getD i.val default) A) := by
  let Z := channels n j L R B z
  let t : Layer K := (Flat.block G,Partial.flags L R i,decide (i ∈ B),z.getD i.val default)
  have he (x : Fin (n i)) (v : List K) :
      state j p (push j t x.val v) = route G (Z i x) (state j q v) := push_eq G _ _ _ _ _
  constructor
  · intro v hv
    obtain ⟨x,hx,hm⟩ := List.mem_flatMap.mp (selected _ _ hv)
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hm
    obtain ⟨y,hy⟩ := h.actual a ha
    let u : Fin (n i) := ⟨x,List.mem_range.mp hx⟩
    refine ⟨Function.update y i u,?_⟩
    change state j p (push j t u.val a) = carry Z _ _
    rw [he,hy,carry_cons,Function.update_self,carry_congr Z C (x := Function.update y i u)
      (y := y) (fun b hb => Function.update_of_ne (by rintro rfl; contradiction) _ _)]
  · intro x
    rw [carry_cons]
    change route G (Z i (x i)) (carry Z C x) ∈ span K (state j p '' {v | v ∈ step j t A})
    have hx : carry Z C x ∈ span K (state j q '' {v | v ∈ A}) := h.spans x
    generalize carry Z C x = y at hx ⊢
    induction hx using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨a,ha,rfl⟩ := hy
      rw [← he]
      exact linear _ _ (List.mem_flatMap.mpr ⟨(x i).val,List.mem_range.mpr (x i).isLt,
        List.mem_map.mpr ⟨a,ha,rfl⟩⟩)
    | zero => simp
    | add _ _ _ _ h₁ h₂ => rw [map_add]; exact add_mem h₁ h₂
    | smul r _ _ h' => rw [map_smul]; exact smul_mem _ _ h'

def FitsSize (P : K → Prop) (Z : Channels K n j) :
    {w : List (Fin d)} → {p : ℕ} → Train K n w p → Prop
  | _,_,.nil => True
  | _,_,.cons G C => FitsSize P Z C ∧ ∀ x y, P (carry Z (.cons G C) x y)

theorem captures (C : Train K n w p) (hn : w.Nodup) (x₀ : Coord n)
    (hs : FitsSize P (channels n j L R B z) C)
    (hw : ∀ t ≤ w.length, C.bond t ≤ N) (hg : Preserves P 1 (j*j*N) guard) :
    Captures (channels n j L R B z) C (sweep j guard (path L R B z C)) := by
  let Z := channels n j L R B z
  induction C with
  | nil =>
    have he (x : Coord n) :
        state j 1 ((keys j 1).map (fun _ => (1 : K))) = carry Z .nil x := by
      funext a
      rw [tabulate]
      simp [carry,Train.weighted,Matrix.one_apply,Fin.eq_zero]
    simp only [path,sweep,List.foldr_nil]
    constructor
    · intro v hv
      obtain rfl := List.mem_singleton.mp hv
      exact ⟨x₀,he _⟩
    · exact fun x => subset_span ⟨_,List.mem_singleton_self _,he x⟩
  | @cons i w p q G C ih =>
    obtain ⟨hi,hn⟩ := List.nodup_cons.mp hn
    rw [FitsSize] at hs
    have hx := ih hn hs.1 (fun t ht => hw (t+1) (Nat.succ_le_succ ht))
    let A := sweep j guard (path L R B z C)
    let U := step j (Flat.block G,Partial.flags L R i,decide (i ∈ B),z.getD i.val default) A
    have hU : Captures Z (.cons G C) U := advance G C hi hx
    have cap : (keys j p).length ≤ maxRank 1 (j*j*N) := by
      rw [keys_size,maxRank,Nat.factorial_one,one_mul,pow_one]
      exact Nat.mul_le_mul_left _ (hw 0 (Nat.zero_le _))
    have hmap (v : List K) (hv : v ∈ U) : ∃ f : Key → K, v = (keys j p).map f := by
      obtain ⟨x,_,h⟩ := List.mem_flatMap.mp (selected _ _ hv)
      obtain ⟨a,_,rfl⟩ := List.mem_map.mp h
      exact ⟨_,rfl⟩
    have hb : guard U = U := by
      apply hg U ((RawBasis.count _ _).trans cap)
      · intro v hv
        obtain ⟨f,rfl⟩ := hmap v hv
        simpa using cap
      · intro v hv x hx
        obtain ⟨u,hu⟩ := hU.actual v hv
        obtain ⟨f,rfl⟩ := hmap v hv
        obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hx
        obtain ⟨y,rfl⟩ := (keys_mem _).mp ha
        rw [← tabulate f y,hu]
        exact hs.2 u y
    change Captures Z _ (guard U)
    rw [hb]
    exact hU

end TTOrder.FlatChannels
