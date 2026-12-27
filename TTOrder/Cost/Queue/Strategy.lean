module

public import TTOrder.Cost.Queue.Gate
public import TTOrder.Cost.FlatGrow

/-! The arithmetic branch receives the target set, its family of
removable blocks and the exact cut rank. Both the pivot axes and all
later requests can be recovered from these data. -/

@[expose] public section
namespace TTOrder.Queue

open Search Finset

abbrev Heavy := Store → Word → Batch → ℕ → Instruction

def strategy (g : Word) (r : FlatBook.Ask) (h : Heavy) : Rows := fun m J H S k =>
  gate g r J S <|
    let p := FlatGrow.grow g r S k J H
    let F := FlatGrow.family g r p.1 p.2 S
    if decide (F.length < 177) then branchAll J S else h m S F (FlatBook.cut g r S)

variable {I K : Type} [DecidableEq I] [Fintype I] [Field K] {n : I → ℕ}
  {v : View I} {T : Tensor K n} {r : FlatBook.Ask} {h : Heavy}

def Resolves (v : View I) (T : Tensor K n) (h : Heavy) :=
  ∀ m J H S k, ∀ a f, Decoded v T m (S \ J).card a f →
    ∀ p, Prepare.Ready T J H S k p → ∀ l, Lists l v p.pieces →
      ∃ b, Rule T a J H S k b ∧ Match v T J (h m (v.key S) l p.size) b

omit [Fintype I] in
theorem Lists.length {l : Batch} {U : Finset (Finset I)} (h : Lists l v U) :
    l.length = U.card := by
  rw [← List.toFinset_card_of_nodup h.1,h.2,card_image_of_injective _ v.inj]

variable [Infinite K]

theorem Resolves.local_row (hr : FlatBook.Accurate v T r) (hh : Resolves v T h) :
    Local v T (strategy v.ground r h) := by
  intro m J H S k hj hd hk hg a f hm
  apply gate_spec hr
  intro h4 hn
  let p := (Prepare.grow v.order S k J H).run (Prepare.oracle T)
  have hx := Prepare.grow_spec (FlatBook.cover v) hj hd h4 (h4.trans hg)
  change Product.Witness T p.1 p.2 S ∧ _ at hx
  obtain ⟨hw,hL,hR,h₁,h₂⟩ := hx
  let F := Product.family T p.1 p.2 S
  let l := FlatGrow.family (FlatBook.ground v) r (v.key p.1) (v.key p.2) (v.key S)
  have hf : Lists l v F := FlatGrow.family_key hr _ _ _
  dsimp only
  change ∃ b, Rule T a J H S k b ∧ Match v T J
    (let p := FlatGrow.grow (FlatBook.ground v) r (v.key S) k (v.key J) (v.key H)
     let F := FlatGrow.family (FlatBook.ground v) r p.1 p.2 (v.key S)
     if decide (F.length < 177) then branchAll (v.key J) (v.key S)
     else h m (v.key S) F (FlatBook.cut (FlatBook.ground v) r (v.key S))) b
  rw [FlatGrow.grow_key hr S J H hk,hr.cut_key,min_eq_left (by omega)]
  change ∃ b, Rule T a J H S k b ∧ Match v T J
    (if decide (l.length < 177) then branchAll (v.key J) (v.key S)
     else h m (v.key S) l (cutRank T S)) b
  rw [hf.length]
  split
  · next hlt => exact ⟨_,.split ⟨_,_,hw,hL,hR,h₁,h₂,of_decide_eq_true hlt⟩,branch_match⟩
  · next hge =>
      have hy : Prepare.Ready T J H S k ⟨p.1,p.2,F,cutRank T S⟩ :=
        ⟨hw,hL,hR,h₁,h₂,hn,rfl,le_of_not_gt (mt decide_eq_true hge),rfl⟩
      exact hh m J H S k a f hm _ hy l hf

end TTOrder.Queue
