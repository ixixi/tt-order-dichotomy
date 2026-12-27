module

public import TTOrder.Cost.FlatPivot.Basic

/-! Row selection ignores the labels. Its projection is exactly the
partial scan, and every retained label still produces its own row. -/

@[expose] public section
namespace TTOrder.FlatPivot

open Local RawBasis Height Partial Oracle Encoding
variable {K I : Type} [Field K] [DecidableEq I] {n : I → ℕ}
  {w : List I} {p q j N : ℕ} {P : K → Prop} {S : Finset K} {keep : Pool K → Pool K}

def plan (n : I → ℕ) (j : ℕ) (L R : Finset I) (z : I → Partial.Symbol K) : Plan K n j :=
  fun i => spec (n i) j (flags L R i) (z i)

structure Tracks (S : Finset K) (j : ℕ) (C : Train K n w p) (L R : Finset I) (A : Pool K) : Prop where
  rows : A.map Prod.fst = Partial.sweep S j id (path L R C)
  trace : ∀ a ∈ A, ∃ (z : I → Partial.Symbol K) (f : Key j → K),
    a.1 = (keys j p).map f ∧ a.2 = w.map z ∧
    state j p a.1 = bundle C (plan n j L R z) ∧ ∀ i ∈ w, z i ∈ choices S j (n i)

theorem advance (L R : Finset I) {i : I} (G : Core K (n i) p q)
    (C : Train K n w q) (hi : i ∉ w) {A : Pool K} (h : Tracks S j C L R A) :
    Tracks S j (.cons G C) L R (update S j (Flat.block G,flags L R i) A) := by
  constructor
  · rw [rows_update,h.rows]; rfl
  intro a ha
  obtain ⟨u,hu,ha⟩ := List.mem_flatMap.mp (subset _ _ ha)
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp ha
  obtain ⟨z,_,_,he,hb,hz⟩ := h.trace v hv
  let y := Function.update z i u
  have hy (k) (hk : k ∈ w) : y k = z k :=
    Function.update_of_ne (by rintro rfl; contradiction) _ _
  refine ⟨y,act (Flat.block G,flags L R i) u v.1,rfl,?_,?_,?_⟩
  · simp only [he,List.map_cons,show y i = u from Function.update_self ..]
    exact congrArg (List.cons u) (List.map_congr_left hy).symm
  · change state j p (Partial.push j _ _ _) = _
    have hc (k) (hk : k ∈ w) : plan n j L R y k = plan n j L R z k := by rw [plan,plan,hy k hk]
    rw [Partial.push_eq,hb,bundle_cons,bundle_agree C _ _ hc]
    simp only [plan,y,Function.update_self]
  · intro k hk
    rcases List.mem_cons.mp hk with rfl|hk
    · rw [show y k = u from Function.update_self ..]; exact hu
    rw [hy k hk]; exact hz k hk

theorem tracks (L R : Finset I) (C : Train K n w p) (hn : w.Nodup)
    (hm : ∀ i, 0 < n i) (hs : FitsSize P S j L R C)
    (hw : ∀ t ≤ w.length, C.bond t ≤ N)
    (hl : w.length ≤ N) (hd : ∀ i, n i ≤ N) (hg : Guard P S j N keep) :
    Tracks S j C L R (travel S j keep (path L R C)) := by
  induction C with
  | nil =>
    refine ⟨rfl,?_⟩
    intro a ha
    obtain rfl := List.mem_singleton.mp ha
    refine ⟨fun _ => ([],[]),fun _ => 1,rfl,rfl,?_,by simp⟩
    rw [bundle_nil]
    exact funext fun x => tabulate (fun _ => 1) x
  | @cons i w p q G C ih =>
    obtain ⟨hi,hn⟩ := List.nodup_cons.mp hn
    rw [FitsSize] at hs
    have h := ih hn hs.1 (fun t ht => hw (t+1) (Nat.succ_le_succ ht))
      ((Nat.le_succ _).trans hl)
    let A := travel S j keep (path L R C)
    let B := update S j (Flat.block G,flags L R i) A
    have hB : Tracks S j (.cons G C) L R B := advance L R G C hi h
    have cap : (keys j p).length ≤ maxRank j N := by
      rw [keys_size,maxRank]
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (hw 0 (Nat.zero_le _)) _)
    have he : keep B = B := by
      apply hg
      · rw [← List.length_map (f := Prod.fst),hB.rows,path,Partial.sweep,List.foldr_cons,id,
          Partial.step]
        exact (RawBasis.count _ _).trans cap
      intro a ha
      obtain ⟨z,f,hf,hz,hv,ht⟩ := hB.trace _ ha
      refine ⟨by simpa [hf] using cap,?_,by simpa [hz] using hl,?_⟩
      · intro x hx
        rw [hf] at hx hv
        obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hx
        obtain ⟨b,rfl⟩ := (keys_mem _).mp hk
        rw [← tabulate f b,hv]
        exact hs.2 _ (fun a ha => (chosen _ _ a (hm a) _).mpr ⟨_,ht a ha,rfl⟩) b
      · rw [hz]
        intro u hu
        obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hu
        exact ⟨_,hd a,ht a ha⟩
    change Tracks S j _ L R (keep B)
    rw [he]
    exact hB

end TTOrder.FlatPivot
