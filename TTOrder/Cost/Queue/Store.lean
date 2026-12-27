module

public import TTOrder.Cost.Queue.Record
public import TTOrder.Cost.Prepare.Loaded

/-! The persistent store records two boundary sets and at most one
word. Its mathematical interpretation can change between rounds. -/

@[expose] public section
namespace TTOrder.Queue
open Search Finset

abbrev Block := Word × Word × Word
abbrev Slot := Word × Word × Batch
abbrev Store := List (Word × Slot)

def read (m : Store) (b : Word) : Slot :=
  ((m.filter fun p => decide (p.1 = b)).getD 0 default).2

structure Engine where
  ground : Word
  entries : List Block
  job : Store → Word → Word → ℕ → Job
  guard : Batch → Batch

def Engine.save (e : Engine) (m : Store) (p : Block) : Word × Slot :=
  (p.1,p.2.1,p.2.2,e.guard (e.job m p.2.1 p.2.2 2).out)

def Engine.refresh (e : Engine) (m : Store) : Store := e.entries.map (e.save m)

def Engine.store (e : Engine) : ℕ → Store
  | 0 => []
  | t+1 => e.refresh (e.store t)

def Engine.solve (e : Engine) : Batch :=
  (e.job (e.store e.ground.length) [] [] 3).out

theorem read_map {l : List Block} (hn : (l.map Prod.fst).Nodup)
    (e : Engine) (m : Store) {p : Block} (hp : p ∈ l) :
    read (l.map (e.save m)) p.1 = (e.save m p).2 := by
  induction l with
  | nil => contradiction
  | cons a l ih =>
    rw [List.map_cons,List.nodup_cons] at hn
    rcases List.mem_cons.mp hp with rfl | hh
    · simp [read,Engine.save]
    · have h : (e.save m a).1 ≠ p.1 := fun he =>
        hn.1 (List.mem_map.mpr ⟨p,hh,he.symm⟩)
      unfold read
      rw [List.map_cons,List.filter_cons,ite_eq_right (mt of_decide_eq_true h)]
      exact ih hn.2 hh

variable {I K : Type} [DecidableEq I] [Fintype I] [Field K] {n : I → ℕ}
  {v : View I} {T : Tensor K n} {m : Store} {N t : ℕ} {q : Job} {r : Finset I → ℕ}
  {J G : Finset I} {a : Finset I → Node I}

def word (v : View I) (o : Option (List I)) : Batch :=
  (o.map fun w => w.map v.name).toList

theorem Implements.exact_output (h : Implements q v N r J G a) :
    ∃ o, Correct r J G o ∧ q.out = word v o := by
  have hl : q.out.length ≤ 1 := List.length_take_le 1 _
  cases he : q.out with
  | nil =>
    have hn : ¬ Reach r 4 J G := fun hr => h.complete hr he
    exact ⟨none,⟨by simp,iff_of_true rfl hn⟩,rfl⟩
  | cons y l =>
    obtain ⟨w,hw,hy⟩ := h.answer y (by simp [he])
    rw [he,List.length_cons] at hl
    have hnil : l = [] := List.length_eq_zero_iff.mp (by omega)
    subst l y
    exact ⟨some w,⟨fun u hu => Option.some.inj hu ▸ hw,
      iff_of_false (by simp) (fun hh => hh ⟨w,hw⟩)⟩,rfl⟩

theorem Implements.out_size (h : Implements q v N r J G a) : FitsSpace N q.out := by
  refine ⟨(List.length_take_le 1 _).trans (Nat.le_add_right ..),?_⟩
  intro y hy
  obtain ⟨w,hw,rfl⟩ := h.answer _ hy
  rw [List.length_map]
  refine ⟨hw.length_bound.trans h.size,?_⟩
  intro i hi
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp hi
  exact h.bound _

def Stored (v : View I) (T : Tensor K n) (m : Store) (t : ℕ) :=
  ∀ B : Finset I, B.card < t → Usable T B →
    ∃ X Y o, RankBoundary T 2 B X Y ∧ Correct (cutRank T) X Yᶜ o ∧
      read m (v.key B) = (v.key X,v.key Y,word v o)

def Decoded (v : View I) (T : Tensor K n) (m : Store) (t : ℕ)
    (a : Memo I) (f : Prepare.Values I) :=
  Ready T a t ∧ Prepare.Loaded T a f t ∧ ∀ B : Finset I, B.card < t → Usable T B →
    read m (v.key B) = (v.key (a B).left,v.key (a B).right,word v (f B))

theorem Stored.mono (h : Stored v T m t) {s : ℕ} (hs : s ≤ t) : Stored v T m s :=
  fun B hb => h B (hb.trans_le hs)

theorem Stored.decode (h : Stored v T m t) : ∃ a f, Decoded v T m t a f := by
  classical
  have aux (B : Finset I) : ∃ a : Interval I, B.card < t → Usable T B → Saved T B a ∧
      read m (v.key B) = (v.key a.left,v.key a.right,
        word v (Search.run (cutRank T) a.left a.rightᶜ a.plan)) := by
    by_cases hb : B.card < t ∧ Usable T B
    · obtain ⟨X,Y,o,hg,ho,he⟩ := h _ hb.1 hb.2
      have hj : X ⊆ Yᶜ := fun _ hi => mem_compl.mpr (disjoint_left.mp hg.disjoint hi)
      obtain ⟨u,hu,hr⟩ := replay_table T hj ho
      exact ⟨⟨X,Y,u⟩,fun _ _ => ⟨⟨hg,hu⟩,by dsimp; rwa [hr]⟩⟩
    exact ⟨⟨∅,∅,fun _ => stop I⟩,fun h₁ h₂ => (hb ⟨h₁,h₂⟩).elim⟩
  choose a ha using aux
  exact ⟨a,fun B => Search.run (cutRank T) (a B).left (a B).rightᶜ (a B).plan,
    fun B h₁ h₂ => (ha B h₁ h₂).1,fun _ _ _ => rfl,fun B h₁ h₂ => (ha B h₁ h₂).2⟩

end TTOrder.Queue
