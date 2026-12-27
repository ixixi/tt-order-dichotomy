module

public import TTOrder.Cost.Prepare.Batch
public import TTOrder.Cost.Prepare.Plan

/-! Compose the family extraction and auxiliary requests. The previous
memo is needed only at usable interiors strictly smaller than the current
interval. -/

@[expose] public section
namespace TTOrder.Prepare
open Search Finset Product Selection Module

variable {I K : Type} [DecidableEq I] [Fintype I] [Field K] {n : I → ℕ}
  {T : Tensor K n} {L R S J H : Finset I} {k j : ℕ} {m : Memo I} {v : Values I}

def Loaded (T : Tensor K n) (m : Memo I) (v : Values I) (t : ℕ) :=
  ∀ B : Finset I, B.card < t → Usable T B →
    v B = Search.run (cutRank T) (m B).left (m B).rightᶜ (m B).plan

theorem Loaded.mono {s t : ℕ} (h : Loaded T m v t) (he : s ≤ t) :
    Loaded T m v s := fun B hb => h B (hb.trans_le he)

theorem Loaded.lookup [Infinite K] (h : Loaded T m v (S \ J).card)
    (ht : T ≠ 0) (single : ∀ i j, SameComponent T i j)
    (hw : Witness T L R S) (hj : J ⊆ L)
    {F : Finset (Finset I)} {p : Pivot T (outer T L R S) Sᶜ (cutRank T S)}
    {A : Subalgebra K (Matrix (Fin (cutRank T S)) (Fin (cutRank T S)) K)}
    (hf : UniformFamily p.V (family T L R S) F A) (h₂ : finrank K A = 2) :
    Lookup T m v F := by
  intro B hb
  have hpos : (F.erase B).Nonempty := by
    have hc := card_erase_add_one hb
    rw [hf.card,h₂,show familySize 2 = 15 from rfl] at hc
    exact card_pos.mp (by omega)
  obtain ⟨X,hx⟩ := hpos
  obtain ⟨he,hx⟩ := mem_erase.mp hx
  have g := regular_interval_at hw ht single hf h₂ hb hx he
  have hr := regular_smaller hw hj hf hb hx g
  rw [g.boundary.diff] at hr
  exact h B hr ⟨g.strong,_,_,g.boundary⟩

variable [DecidableEq K] {w : List I} (C : Train K n w 1) (m : Memo I) (v : Values I)
  {D W : ℕ}

noncomputable def execute (P : Pivot C.eval L R j)
    (d : Inspect (Finset I)) (F : Finset (Finset I)) (S : Finset I) :=
  let z := d.extract (enumerate w F)
  dispatch C P m v (blockAlgebra P.V z.1) (d.dim z.1) z.2 S

theorem execute_spec [Infinite K] (ht : C.eval ≠ 0) (single : ∀ i j, SameComponent C.eval i j)
    (hn : w.Nodup) (ha : w.toFinset = univ) (hw : C.Bounded W) (hd : ∀ i ∈ w, n i ≤ D)
    (hv : Loaded C.eval m v (S \ J).card)
    (hx : Witness C.eval L R S) (hj : J ⊆ L) (hs : Window.NoSingle C.eval J S)
    (hm : 177 ≤ (family C.eval L R S).card)
    (P : Pivot C.eval (outer C.eval L R S) Sᶜ (cutRank C.eval S))
    {d : Inspect (Finset I)} (he : d.Exact P.V (family C.eval L R S))
    (H : Finset I) (k : ℕ) :
    let a := execute C m v P d (family C.eval L R S) S
    Rule C.eval m J H S k a.1 ∧ a.2 ≤ batchOps (Fintype.card I) w.length D W := by
  let F := family C.eval L R S
  have hl : (enumerate w F).toFinset = F := enumerate_blocks ha
  have hn' : (enumerate w F).Nodup := List.nodup_dedup _
  obtain ⟨_,_,hz,hr,hf⟩ := he.uniform hl hn' hx.good hm
    (fun B _ => P.identity_mem B) (fun _ hb => hx.dimension P single (by omega) hb)
    (fun _ hb _ hE hne => P.commute_space (hx.tight hb) (hx.tight hE)
      (blocks_disjoint hb hE hne))
  unfold F at hr
  simp only [execute,hr]
  exact dispatch_spec C m v hf rfl hz (hv.lookup ht single hx hj hf)
    hn ha hw hd hx hj hs H k

end TTOrder.Prepare
