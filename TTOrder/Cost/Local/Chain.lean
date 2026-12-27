module

public import TTOrder.Cost.Local.Action

/-! Each link of a certificate is a list of rows with one list of
coordinates for each transition out of the next link. Soundness does
not require the lists to be bases or their rows to be reachable. -/

@[expose] public section
namespace TTOrder.Local

open Oracle Fixed

variable {K I : Type} [Field K] [DecidableEq I] {n : I → ℕ}
  {w : List I} {p q j m : ℕ}

structure Frame (K : Type) (j p : ℕ) where
  r : ℕ
  row : Fin r → LiftState K j p

def Bounded (P : K → Prop) (A : Frame K j p) : Prop :=
  A.r ≤ j.factorial * p^j ∧ ∀ a x, P (A.row a x)

def Link (P : K → Prop) (A : Frame K j p) (B : Frame K j q)
    (G : Fin m → Matrix (Fin p) (Fin q) K) (l : Bool) : Prop :=
  ∀ (z : Fin j → Fin m) (a : Fin B.r), ∃ c : Fin A.r → K, (∀ i, P (c i)) ∧
    ∑ i, c i • A.row i = move G l z (B.row a)

def Chain (P : K → Prop) (S : Finset I) :
    {w : List I} → {p : ℕ} → Train K n w p → Frame K j p → Prop
  | _,_,.nil,A => Bounded P A ∧ A.r = 1 ∧ ∀ a, A.row a = 1
  | _,_,.cons (i := i) G C,A => Bounded P A ∧
      ∃ B, Chain P S C B ∧ Link P A B G (decide (i ∈ S))

def Certified (P : K → Prop) (C : Train K n w 1) (S : Finset I) (j : ℕ) : Prop :=
  ∃ A : Frame K j 1, Chain P S C A ∧ ∀ a, readout K j (A.row a) = 0

theorem sound (P : K → Prop) (C : Train K n w p) (S : Finset I)
    (A : Frame K j p) (h : Chain P S C A)
    (g : LiftState K j p →ₗ[K] K) (hz : ∀ a, g (A.row a) = 0) (u : Choices n j) :
    g (point C S u) = 0 := by
  induction C with
  | nil =>
    rw [Chain] at h
    let a : Fin A.r := ⟨0,by rw [h.2.1]; decide⟩
    rw [point_nil,← h.2.2 a,hz]
  | @cons i v p q G C ih =>
    rw [Chain] at h
    obtain ⟨_,B,hB,hm⟩ := h
    rw [point_cons]
    apply ih B hB (g.comp (move G (decide (i ∈ S)) (u i)))
    intro a
    obtain ⟨c,_,he⟩ := hm (u i) a
    rw [LinearMap.comp_apply,← he,map_sum]
    simp [hz]

theorem certified_sound [Fintype I] (P : K → Prop) (C : Train K n w 1) (S : Finset I)
    (b : ℕ) (h : Certified P C S (b+1)) : cutRank C.eval S ≤ b := by
  obtain ⟨A,hA,hz⟩ := h
  rw [cutRank_le_iff]
  intro u
  rw [← point_readout]
  exact sound P C S A hA _ hz u

/-- Bounds needed only for constructing a short certificate. -/
def Short (P : K → Prop) (C : Train K n w p) (S : Finset I) (j : ℕ) : Prop :=
  (∀ (u : Choices n j) x, P (point C S u x)) ∧
  ∀ {r : ℕ} (v : Fin r → Choices n j), LinearIndependent K (fun i => point C S (v i)) →
    ∀ (u : Choices n j) (c : Fin r → K), (∑ i, c i • point C S (v i)) = point C S u →
    ∀ i, P (c i)

def Throughout (P : K → Prop) (S : Finset I) (j : ℕ) :
    {w : List I} → {p : ℕ} → Train K n w p → Prop
  | _,_,.nil => P 1
  | _,_,.cons G C => Short P (.cons G C) S j ∧ Throughout P S j C

theorem chain_exists [Fintype I] (P : K → Prop) (S : Finset I)
    (C : Train K n w p) (hn : w.Nodup) (u₀ : Choices n j)
    (hs : Throughout P S j C) :
    ∃ A : Frame K j p, Chain P S C A ∧ ∀ a, ∃ u, A.row a = point C S u := by
  induction C with
  | nil =>
    rw [Throughout] at hs
    refine ⟨⟨1,fun _ => 1⟩,?_,fun _ => ⟨u₀,(point_nil S u₀).symm⟩⟩
    rw [Chain]
    exact ⟨⟨by simp only [one_pow,mul_one]; exact Nat.factorial_pos j,fun _ _ => hs⟩,rfl,fun _ => rfl⟩
  | @cons i w p q G C ih =>
    rw [Throughout] at hs
    obtain ⟨hi,hw⟩ := List.nodup_cons.mp hn
    obtain ⟨B,hB,hrow⟩ := ih hw hs.2
    obtain ⟨r,hr,v,hv,he⟩ := select (.cons G C) S j
    let A : Frame K j p := ⟨r,fun a => point (.cons G C) S (v a)⟩
    refine ⟨A,?_,fun a => ⟨v a,rfl⟩⟩
    rw [Chain]
    refine ⟨⟨hr,fun a => hs.1.1 (v a)⟩,B,hB,fun z a => ?_⟩
    obtain ⟨u,hu⟩ := hrow a
    obtain ⟨c,hc⟩ := he (Function.update u i z)
    refine ⟨c,hs.1.2 v hv _ c hc,?_⟩
    rw [hu,← point_update C S u hi z]
    simpa only [A,point_cons,Function.update_self] using hc

theorem certified_iff [Fintype I] (P : K → Prop) (C : Train K n w 1)
    (S : Finset I) (b : ℕ) (hn : w.Nodup) (x : Coord n)
    (hs : Throughout P S (b+1) C) :
    Certified P C S (b+1) ↔ cutRank C.eval S ≤ b := by
  refine ⟨certified_sound P C S b,fun h => ?_⟩
  obtain ⟨A,hc,ha⟩ := chain_exists P S C hn (fun i _ => x i) hs
  refine ⟨A,hc,fun a => ?_⟩
  obtain ⟨u,hu⟩ := ha a
  rw [hu,point_readout]
  exact (cutRank_le_iff _ S b).mp h u

end TTOrder.Local
