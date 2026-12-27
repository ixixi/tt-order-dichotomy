module

public import TTOrder.Cost.Trace.Basic

/-! The assignments for retained rows lift from the suffix to the full
input without changing any physical value already recorded. -/

@[expose] public section
namespace TTOrder.Labelled

open Local RawBasis Oracle Fixed Encoding Height
variable {K I : Type} [Field K] [DecidableEq I] {n : I → ℕ}
  {w : List I} {p q j N : ℕ} {P : K → Prop} {keep : Pool K → Pool K}

def label (w : List I) (u : Choices n j) : Label := w.map fun i => key (u i)

structure Tracks (j : ℕ) (C : Train K n w p) (S : Finset I) (A : Pool K) : Prop where
  rows : A.map Prod.fst = scan j id (track S C)
  trace : ∀ a ∈ A, ∃ (u : Choices n j) (f : Key j → K),
    a.1 = (keys j p).map f ∧ a.2 = label w u ∧ state j p a.1 = point C S u

theorem lift (S : Finset I) {i : I} (G : Core K (n i) p q)
    (C : Train K n w q) (hi : i ∉ w) {A : Pool K} (h : Tracks j C S A) :
    Tracks j (.cons G C) S (update j (Flat.block G,decide (i ∈ S)) A) := by
  constructor
  · rw [rows_update,h.rows]; rfl
  intro a ha
  obtain ⟨z,hz,ha⟩ := List.mem_flatMap.mp (subset _ _ ha)
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp ha
  obtain ⟨y,rfl⟩ := (mem_tuples (n := n i) _).mp hz
  obtain ⟨u,f,_,he,hp⟩ := h.trace v hv
  refine ⟨Function.update u i y,advance (Flat.block G) (decide (i ∈ S)) (key y) v.1,rfl,?_,?_⟩
  · simp only [he,label,List.map_cons,Function.update_self]
    congr 1
    apply List.map_congr_left
    intro t ht
    rw [Function.update_of_ne (show t ≠ i by rintro rfl; contradiction)]
  · change state j p (push j _ _ (key y) _) = _
    rw [push_eq,hp,point_cons,point_update C S u hi,Function.update_self]

theorem stable (S : Finset I) {i : I} (G : Core K (n i) p q) (C : Train K n w q)
    (hi : i ∉ w) {A : Pool K} (h : Tracks j C S A)
    (hl : (i::w).length ≤ N) (hd : ∀ i, n i ≤ N) (hp : p ≤ N)
    (hs : Short P (.cons G C) S j) (hg : Guard P j N keep) :
    keep (update j (Flat.block G,decide (i ∈ S)) A) =
      update j (Flat.block G,decide (i ∈ S)) A := by
  have hk : (keys j p).length ≤ maxRank j N := by
    rw [keys_size,maxRank]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hp _)
  apply hg
  · rw [← List.length_map (f := Prod.fst),rows_update,RawBasis.step]
    exact (RawBasis.count _ _).trans hk
  · intro a ha
    obtain ⟨u,f,he,hw,hv⟩ := (lift S G C hi h).trace _ ha
    refine ⟨by simpa [he] using hk,?_,by simpa [hw,label] using hl,?_⟩
    · intro x hx
      rw [he] at hx hv
      obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hx
      obtain ⟨b,rfl⟩ := (keys_mem _).mp hk
      rw [← tabulate f b,hv]
      exact hs.1 u b
    · rw [hw]
      intro z hz
      obtain ⟨a,_,rfl⟩ := List.mem_map.mp hz
      exact key_digits _ (hd a)

theorem tracks (S : Finset I) (C : Train K n w p) (hn : w.Nodup) (u₀ : Choices n j)
    (hs : Throughout P S j C) (hw : ∀ t ≤ w.length, C.bond t ≤ N)
    (hl : w.length ≤ N) (hd : ∀ i, n i ≤ N) (hg : Guard P j N keep) :
    Tracks j C S (travel j keep (track S C)) := by
  induction C with
  | nil =>
    refine ⟨rfl,?_⟩
    intro a ha
    obtain rfl := List.mem_singleton.mp ha
    refine ⟨u₀,fun _ => 1,rfl,rfl,?_⟩
    rw [point_nil]
    exact funext fun x => tabulate (fun _ => 1) x
  | @cons i w p q G C ih =>
    obtain ⟨hi,hn⟩ := List.nodup_cons.mp hn
    rw [Throughout] at hs
    have h := ih hn hs.2 (fun t ht => hw (t+1) (Nat.succ_le_succ ht))
      ((Nat.le_succ _).trans hl)
    change Tracks j _ S (keep (update j _ (travel j keep (track S C))))
    rw [stable _ G C hi h hl hd (hw 0 (Nat.zero_le _)) hs.1 hg]
    exact lift _ _ _ hi h

end TTOrder.Labelled
