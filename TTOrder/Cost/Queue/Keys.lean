module

public import TTOrder.Upper.Search

/-! Lists of reached keys. Codes use the global axis numbers even for
a search inside one factor. A size guard bounds malformed runs. -/

@[expose] public section
namespace TTOrder.Queue

open Finset Search

abbrev Word := List ℕ
abbrev Batch := List Word

structure View (I : Type) where
  name : I ↪ ℕ
  order : List I
  nodup : order.Nodup
  cover : ∀ i, i ∈ order

variable {I : Type} [DecidableEq I]

def View.key (v : View I) (S : Finset I) : Word :=
  (v.order.filter fun i => decide (i ∈ S)).map v.name

theorem View.mem (v : View I) (S : Finset I) (i : I) : v.name i ∈ v.key S ↔ i ∈ S := by
  simp [key,v.cover,v.name.injective.eq_iff]

theorem View.inj (v : View I) : Function.Injective v.key := by
  intro S T h
  ext i
  rw [← v.mem,h,v.mem]

theorem View.length (v : View I) (S : Finset I) : (v.key S).length = S.card := by
  rw [key,List.length_map,← List.toFinset_card_of_nodup (v.nodup.filter _)]
  congr 1
  ext i
  simp [v.cover]

structure Job where
  goal : Word
  next : Word → Batch
  lift : Word → Word → Batch
  test : Word → Word → Bool
  guard : Batch → Batch

def Job.grow (q : Job) (l : Batch) : Batch := (q.goal :: l.flatMap q.next).dedup

def Job.keys (q : Job) : ℕ → Batch
  | 0 => [q.goal]
  | t+1 => q.guard (q.grow (q.keys t))

variable [Fintype I] {v : View I} {q : Job} {a : Finset I → Node I}
  {r : Finset I → ℕ} {J G S : Finset I} {N t : ℕ}

def FitsSpace (N : ℕ) (l : Batch) := l.length ≤ tableBound N 182 ∧
  ∀ w ∈ l, w.length ≤ N ∧ ∀ i ∈ w, i < N

structure Implements (q : Job) (v : View I) (N : ℕ) (r : Finset I → ℕ)
    (J G : Finset I) (a : Finset I → Node I) : Prop where
  size : Fintype.card I ≤ N
  bound : ∀ i, v.name i < N
  schedule : Schedule r J G a
  rows : (reached a G G.card).card ≤ tableBound N 182
  keeps : ∀ l, FitsSpace N l → q.guard l = l
  goal : q.goal = v.key G
  next : ∀ S, J ⊆ S → S ⊆ G → ∀ y, y ∈ q.next (v.key S) ↔
    ∃ Y ∈ (a S).children, v.key Y = y
  lift : ∀ S, J ⊆ S → S ⊆ G → ∀ Y ∈ (a S).children, ∀ w, Walk r 4 J Y w →
    ∀ u ∈ (a S).lift w, u.map v.name ∈ q.lift (v.key S) (w.map v.name)
  test : ∀ S, J ⊆ S → S ⊆ G → ∀ y, q.test (v.key S) y = true ↔
    ∃ w, Walk r 4 J S w ∧ w.map v.name = y

def Lists (l : Batch) (v : View I) (U : Finset (Finset I)) :=
  l.Nodup ∧ l.toFinset = U.image v.key

omit [Fintype I] in
theorem Lists.mem {l : Batch} {U : Finset (Finset I)} (h : Lists l v U) (w : Word) :
    w ∈ l ↔ ∃ Y ∈ U, v.key Y = w := by
  rw [← List.mem_toFinset,h.2,mem_image]

namespace Implements

variable (h : Implements q v N r J G a)
include h

theorem step {l : Batch} (hl : Lists l v (reached a G t)) :
    Lists (q.grow l) v (reached a G (t+1)) := by
  refine ⟨List.nodup_dedup _,?_⟩
  ext y
  simp only [Job.grow,List.mem_toFinset,List.mem_dedup,List.mem_cons,h.goal,List.mem_flatMap,
    mem_image,reached,mem_insert,mem_biUnion]
  constructor
  · rintro (rfl | ⟨w,hw,hy⟩)
    · exact ⟨G,Or.inl rfl,rfl⟩
    obtain ⟨S,hs,rfl⟩ := (hl.mem _).mp hw
    obtain ⟨hj,hg⟩ := h.schedule.inside hs
    obtain ⟨Y,hY,rfl⟩ := (h.next S hj hg _).mp hy
    exact ⟨Y,Or.inr ⟨S,hs,hY⟩,rfl⟩
  · rintro ⟨Y,rfl | ⟨S,hs,hy⟩,rfl⟩
    · exact .inl rfl
    obtain ⟨hj,hg⟩ := h.schedule.inside hs
    exact .inr ⟨_,(hl.mem _).mpr ⟨S,hs,rfl⟩,(h.next S hj hg _).mpr ⟨Y,hy,rfl⟩⟩

theorem space {l : Batch} (hl : Lists l v (reached a G t)) (ht : t ≤ G.card) :
    FitsSpace N l := by
  constructor
  · rw [← List.toFinset_card_of_nodup hl.1,hl.2]
    exact card_image_le.trans ((card_le_card (reached_mono a G ht)).trans h.rows)
  intro w hw
  obtain ⟨S,_,rfl⟩ := (hl.mem w).mp hw
  rw [v.length]
  refine ⟨(card_le_univ S).trans h.size,?_⟩
  intro i hi
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp hi
  exact h.bound _

theorem keys (ht : t ≤ G.card) : Lists (q.keys t) v (reached a G t) := by
  induction t with
  | zero => simp [Lists,Job.keys,h.goal,reached]
  | succ t ih =>
    have hl := h.step (ih (Nat.le_of_succ_le ht))
    rw [Job.keys,h.keeps _ (h.space hl ht)]
    exact hl

theorem all_keys : Lists (q.keys q.goal.length) v (reached a G G.card) := by
  rw [h.goal,v.length]
  exact h.keys le_rfl

end Implements
end TTOrder.Queue
