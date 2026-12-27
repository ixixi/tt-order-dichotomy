module

public import TTOrder.Cost.Local.Equations
public import TTOrder.Cost.ClockBits.Reindex

/-! Adjacent equations in the list imply a rank bound on the decoded
tensor. No size, independence or distinct-key hypothesis is used. -/

@[expose] public section
namespace TTOrder.Local
open Flat Encoding
variable {K I : Type} [Field K] [DecidableEq K] [DecidableEq I] {n : I → ℕ}
  {w : List I} {p q j : ℕ}

def Pass (S : Finset I) (C : Train K n w p) (t : List (Raw K j)) : Prop :=
  t.length = w.length + 1 ∧ terminal (t.getD w.length default) = true ∧
    ∀ i, ∀ hi : i < w.length, transition (t.getD i default) (t.getD (i+1) default)
      ((data C).getD i default) (decide (w[i] ∈ S)) = true

theorem pass_cons (S : Finset I) {i : I} (G : Core K (n i) p q) (C : Train K n w q)
    (A : Raw K j) (t : List (Raw K j)) :
    Pass S (.cons G C) (A::t) ↔
    transition A (t.getD 0 default) (Flat.block G) (decide (i ∈ S)) = true ∧ Pass S C t := by
  simp only [Pass,List.length_cons,Nat.succ.injEq,List.getD_cons_succ,data]
  constructor
  · rintro ⟨hl,ht,ha⟩
    refine ⟨?_,hl,ht,fun k hk => ?_⟩
    · exact ha 0 (Nat.zero_lt_succ _)
    · simpa only [List.getD_cons_succ,List.getElem_cons_succ] using ha (k+1) (Nat.succ_lt_succ hk)
  · rintro ⟨h,hl,ht,ha⟩
    refine ⟨hl,ht,?_⟩
    rintro (_|k) hk
    · simpa only [List.getD_cons_zero,List.getElem_cons_zero] using h
    · simpa only [List.getD_cons_succ,List.getElem_cons_succ] using ha k (Nat.lt_of_succ_lt_succ hk)

theorem pass_sound (S : Finset I) (C : Train K n w p) (t : List (Raw K j))
    (h : Pass S C t) : Chain (fun _ => True) S C (readFrame p (t.getD 0 default)) := by
  induction C generalizing t with
  | nil =>
    obtain ⟨h₁,h₂⟩ := (terminal_iff _).mp h.2.1
    rw [Chain]
    refine ⟨⟨?_,fun _ _ => trivial⟩,h₁,h₂⟩
    change (t.getD 0 default).1 = 1 at h₁
    simp only [readFrame,h₁,one_pow,mul_one]
    exact Nat.factorial_pos j
  | @cons i w p q G C ih =>
    cases t with
    | nil => simp [Pass] at h
    | cons A t =>
      obtain ⟨ha,ht⟩ := (pass_cons _ _ _ _ _).mp h
      obtain ⟨hr,hc⟩ := (transition_iff _ _ _ _).mp ha
      rw [List.getD_cons_zero,Chain]
      exact ⟨⟨hr,fun _ _ => trivial⟩,_,ih t ht,fun z a =>
        ⟨_,fun _ => trivial,hc z a⟩⟩

variable {d : ℕ} {n' : Fin d → ℕ}

theorem sweep_iff (C : Train K n' (List.finRange d) 1) (w : List (Fin d))
    (t : List (Raw K j)) :
    sweep (data C) (w.map Fin.val) t = true ↔
      initial (t.getD 0 default) = true ∧ Pass w.toFinset C t := by
  have hm (i : ℕ) (hi : i < (List.finRange d).length) :
      decide (i ∈ w.map Fin.val) = decide ((List.finRange d)[i] ∈ w.toFinset) := by
    have hd : i < d := by simpa using hi
    have e : (List.finRange d)[i] = ⟨i,hd⟩ := by simp
    rw [e]
    have h : i ∈ w.map Fin.val ↔ (⟨i,hd⟩ : Fin d) ∈ w.toFinset := by
      exact ⟨fun h => by
        obtain ⟨v,hv,rfl⟩ := List.mem_map.mp h
        exact List.mem_toFinset.mpr hv,fun h =>
          List.mem_map.mpr ⟨_,List.mem_toFinset.mp h,rfl⟩⟩
    simp only [h]
  simp only [sweep,Bool.and_eq_true,decide_eq_true_eq,Flat.length,List.all_eq_true,
    List.mem_range,Pass]
  constructor
  · rintro ⟨⟨⟨hl,ha⟩,ht⟩,he⟩
    exact ⟨ha,hl,ht,fun i hi => by rw [← hm i hi]; exact he i hi⟩
  · rintro ⟨ha,hl,ht,he⟩
    exact ⟨⟨⟨hl,ha⟩,ht⟩,fun i hi => by rw [hm i hi]; exact he i hi⟩

theorem sweep_sound (C : Train K n' (List.finRange d) 1) (w : List (Fin d))
    (b : ℕ) (t : List (Raw K (b+1))) (h : sweep (data C) (w.map Fin.val) t = true) :
    cutRank C.eval w.toFinset ≤ b := by
  obtain ⟨h₀,h₁⟩ := (sweep_iff C w t).mp h
  exact certified_sound (fun _ => True) C _ b
    ⟨_,pass_sound _ _ _ h₁,(initial_iff _).mp h₀⟩

theorem check_sound {c : Code K} (r : Reader c) (b : ℕ)
    (s : Bits) (z : Cert K (b+1)) (h : check c (b+1) s z = true) :
    Accepts r b s := by
  rcases z with ⟨u,p,t⟩
  simp only [check,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,List.mem_range] at h
  obtain ⟨⟨⟨hu,hv⟩,_⟩,ha⟩ := h
  obtain ⟨X,hx,rfl⟩ := (Flat.decode_iff r s u).mp hu
  rw [Flat.length,List.length_finRange] at hv ha
  obtain ⟨w,hn,he,rfl⟩ := Fixed.valid_decode X.d X.nonempty p hv
  have hl := List.toFinset_card_of_nodup hn
  rw [he,Finset.card_univ,Fintype.card_fin] at hl
  rw [accepts_iff_of_decode r hx]
  refine ⟨w,hn,he,fun i _ hi => ?_⟩
  have hh := ha i (by omega)
  rw [← List.map_take] at hh
  exact sweep_sound X.train (w.take i) b _ hh

end TTOrder.Local
