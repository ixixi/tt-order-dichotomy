module

public import TTOrder.Cost.Queue.Engine

/-! An implementation of one row suffices for the full connected
search. It need only list all children and cover the required lifts
of legal words. Spurious proposed lifts are discarded by verification. -/

@[expose] public section
namespace TTOrder.Queue

open Search Finset

structure Instruction where
  next : Batch
  lift : Word → Batch

abbrev Rows := Store → Word → Word → Word → ℕ → Instruction

variable {I K : Type} [DecidableEq I] [Fintype I] [Field K] {n : I → ℕ}
  {v : View I} {T : Tensor K n} {m : Store} {N k : ℕ}
  {J G S H : Finset I} {r : FlatBook.Ask} {u : Rows} {c : Batch → Batch}

structure Match (v : View I) (T : Tensor K n) (J : Finset I)
    (b : Instruction) (a : Node I) : Prop where
  next : ∀ y, y ∈ b.next ↔ ∃ Y ∈ a.children, v.key Y = y
  lift : ∀ Y ∈ a.children, ∀ w, Walk (cutRank T) 4 J Y w →
    ∀ z ∈ a.lift w, z.map v.name ∈ b.lift (w.map v.name)

def Local (v : View I) (T : Tensor K n) (u : Rows) :=
  ∀ m J H S k, J ⊆ S → Disjoint S H → k ≤ 3 → 4 ≤ partialRank T J H + k →
    ∀ a f, Decoded v T m (S \ J).card a f →
      ∃ b, Rule T a J H S k b ∧ Match v T J (u m (v.key J) (v.key H) (v.key S) k) b

def allowed (g : Word) (r : FlatBook.Ask) (S : Word) := decide (FlatBook.cut g r S ≤ 4)

def submit (g : Word) (r : FlatBook.Ask) (u : Rows) (c : Batch → Batch)
    (m : Store) (J H : Word) (k : ℕ) : Job :=
  ⟨FlatBook.neg g H, fun S => (u m J H S k).next, fun S => (u m J H S k).lift,
    verify (allowed g r) g J,c⟩

def assemble (g : Word) (r : FlatBook.Ask) (u : Rows) (c : Batch → Batch) : Engine :=
  ⟨g,FlatBook.entries g r,submit g r u c,c⟩

theorem allowed_eq (h : FlatBook.Accurate v T r) (S : Finset I) :
    allowed v.ground r (v.key S) = true ↔ cutRank T S ≤ 4 := by
  change decide (FlatBook.cut (FlatBook.ground v) r _ ≤ 4) = true ↔ _
  rw [h.cut_key,decide_eq_true_eq]
  omega

theorem Decoded.mono {a : Memo I} {f : Prepare.Values I} (h : Decoded v T m N a f)
    (hk : k ≤ N) : Decoded v T m k a f :=
  ⟨fun _ h' => h.1 _ (h'.trans_le hk),h.2.1.mono hk,fun _ h' => h.2.2 _ (h'.trans_le hk)⟩

variable [Infinite K]

theorem Local.compile (h : Local v T u) (ht : T ≠ 0) (single : ∀ i j, SameComponent T i j)
    (hr : FlatBook.Accurate v T r) (hN : Fintype.card I ≤ N) (hb : ∀ i, v.name i < N)
    (hc : ∀ l, FitsSpace N l → c l = l) :
    Runs (assemble v.ground r u c) v T N := by
  classical
  refine ⟨ht,single,rfl,FlatBook.entries_correct hr (linked_two single),hc,?_⟩
  intro m J G k hj hk hg hm
  obtain ⟨a,f,hd⟩ := hm.decode
  let ins := fun S => u m (v.key J) (v.key Gᶜ) (v.key S) k
  have aux (S : Finset I) : ∃ b, J ⊆ S → S ⊆ G →
      Rule T a J Gᶜ S k b ∧ Match v T J (ins S) b := by
    by_cases hq : J ⊆ S ∧ S ⊆ G
    · obtain ⟨b,hb⟩ := h m J _ S k hq.1 (disjoint_compl_right.mono_left hq.2) hk hg a f
        (hd.mono (card_le_card (sdiff_subset_sdiff hq.2 (Subset.refl J))))
      exact ⟨b,fun _ _ => hb⟩
    exact ⟨stop I,fun h₁ h₂ => (hq ⟨h₁,h₂⟩).elim⟩
  choose b hh using aux
  have hp : Program T a J G k b := ⟨hj,fun S h₁ h₂ => (hh S h₁ h₂).1⟩
  have he := hp.bounded ht single hd.1
  refine ⟨b,hN,hb,he.1,?_,hc,?_,fun S h₁ h₂ => (hh S h₁ h₂).2.next,
    fun S h₁ h₂ => (hh S h₁ h₂).2.lift,
    fun S h₁ _ _ => verify_iff h₁ (allowed_eq hr)⟩
  · have hx := he.entries
    rw [he.1.visits] at hx
    apply hx.trans
    unfold tableBound
    have hle : k+k+176 ≤ 182 := by omega
    gcongr
    omega
  · change FlatBook.neg (FlatBook.ground v) (v.key Gᶜ) = _
    rw [FlatBook.neg_key,compl_compl]

end TTOrder.Queue
