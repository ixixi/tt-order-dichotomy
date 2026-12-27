module

public import TTOrder.Cost.Local.Limits
public import TTOrderMachine.LocalTime.Basic
public import TTOrderMachine.Length

/-! Bit lengths of the two tables at a layer, a whole sweep, and the
certificate. A product frames its left component. A list frames every
entry, including the unary fields in the lookup keys. -/

@[expose] public section
namespace TTOrder.Local

open Cslib.Encoding Turing.MultiTapeTM Polynomial

variable {K : Type} {j N : ℕ} {e : K ↪ List Bool}

namespace Length

noncomputable def pair (p q : Polynomial ℕ) : Polynomial ℕ := 2*p + 1 + q

noncomputable def items (p q : Polynomial ℕ) : Polynomial ℕ := 2*(p*q) + p

noncomputable def rank (j : ℕ) : Polynomial ℕ := C j.factorial * X^j

noncomputable def frame (j : ℕ) (v : Polynomial ℕ) : Polynomial ℕ :=
  let r := rank j
  let tuple := items (C j) X
  let rowKey := pair r (pair (C (Nat.card (Perm j))) tuple)
  let coeffKey := pair tuple (pair r r)
  pair r (pair (items (r*r) (pair rowKey v)) (items (X^j*r*r) (pair coeffKey v)))

noncomputable def certificate (j k : ℕ) (v : Polynomial ℕ) : Polynomial ℕ :=
  let tables := items (X+1) (items (X+1) (frame j v))
  pair (C k * X) (pair (items X X) tables)

private theorem pair_bound {A B : Type} {f : A ↪ List Bool} {g : B ↪ List Bool}
    {u : A × B} {p q : Polynomial ℕ}
    (hp : (f u.1).length ≤ p.eval N) (hq : (g u.2).length ≤ q.eval N) :
    (encProd f g u).length ≤ (pair p q).eval N := by
  rw [length_encProd]
  simp only [pair,eval_add,eval_mul,eval_one,eval_ofNat]
  exact Nat.add_le_add (Nat.add_le_add_right (Nat.mul_le_mul_left 2 hp) _) hq

private theorem items_bound {A : Type} {f : A ↪ List Bool} {l : List A}
    {p q : Polynomial ℕ} (hl : l.length ≤ p.eval N)
    (ha : ∀ a ∈ l, (f a).length ≤ q.eval N) :
    (encList f l).length ≤ (items p q).eval N := by
  simp only [items,eval_add,eval_mul,eval_ofNat]
  exact (Fixed.list_length_bound f l _ ha).trans
    (Nat.add_le_add (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right _ hl)) hl)

private theorem tuple_bound {l : List ℕ} (hl : Digits j N l) :
    (encList encUnary l).length ≤ (items (C j) X).eval N := by
  apply items_bound
  · rw [eval_C,hl.1]
  · intro a ha
    rw [eval_X,encUnary_apply,List.length_replicate]
    exact hl.2 a ha

private theorem rank_bound {i : ℕ} (hi : i ≤ Height.maxRank j N) :
    (encUnary i).length ≤ (rank j).eval N := by
  rw [encUnary_apply,List.length_replicate,rank,eval_mul,eval_C,eval_pow,eval_X]
  exact hi

theorem frame_bound {P : K → Prop} {v : Polynomial ℕ}
    (hv : ∀ a, P a → (e a).length ≤ v.eval N) {A : Raw K j} (ha : Limits P N A) :
    (encRaw e j A).length ≤ (frame j v).eval N := by
  obtain ⟨hr,hrl,hcl,hrk,hck⟩ := ha
  unfold frame
  refine pair_bound (rank_bound hr) (pair_bound (items_bound ?_ ?_) (items_bound ?_ ?_))
  · simpa only [Height.maxRank,rank,eval_mul,eval_pow,eval_X,eval_C] using hrl
  · intro u hu
    obtain ⟨hi,hx,ha⟩ := hrk u hu
    refine pair_bound (pair_bound (rank_bound hi) (pair_bound ?_ (tuple_bound hx))) (hv _ ha)
    rw [eval_C]
    exact (length_encFinite_lt _).le
  · simpa only [Height.maxRank,rank,eval_mul,eval_pow,eval_X,eval_C] using hcl
  · intro u hu
    obtain ⟨hz,ha,hi,hb⟩ := hck u hu
    exact pair_bound (pair_bound (tuple_bound hz) (pair_bound (rank_bound ha) (rank_bound hi)))
      (hv _ hb)

private theorem data_count (c : Encoding.Code K) (u : Flat.Data K) :
    u.length ≤ (Flat.write c u).length := by
  have hm := Encoding.word_count (fun a : Flat.Block K => Encoding.natCode_pos a.1) u
  simp only [Flat.write,List.length_append]
  omega

theorem certificate_bound [Field K] [DecidableEq K] {P : K → Prop}
    {v : Polynomial ℕ} {k : ℕ} {c : Encoding.Code K} {s : Encoding.Bits} {z : Cert K j}
    (hc : check c j s z = true) (hz : ShortCert P s.length z)
    (hv : ∀ a, P a → (e a).length ≤ v.eval s.length)
    (hu : ∀ u : Flat.Data K, Flat.legal u = true →
      (Flat.encData e u).length ≤ k * (Flat.write c u).length) :
    (encCert e j z).length ≤ (certificate j k v).eval s.length := by
  simp only [check,Bool.and_eq_true,decide_eq_true_eq] at hc
  obtain ⟨⟨⟨⟨hlegal,hwrite⟩,hvalid⟩,_⟩,_⟩ := hc
  have hd := data_count c z.1
  rw [hwrite] at hd
  have hp := (Fixed.valid_iff _ _).mp hvalid
  unfold certificate
  refine pair_bound ?_ (pair_bound (items_bound ?_ ?_) (items_bound ?_ ?_))
  · rw [eval_mul,eval_C,eval_X,← hwrite]
    exact hu _ hlegal
  · rwa [eval_X,hp.length_eq,List.length_range]
  · intro i hi
    rw [eval_X,encUnary_apply,List.length_replicate]
    exact (List.mem_range.mp (hp.mem_iff.mp hi)).le.trans hd
  · rw [eval_add,eval_X,eval_one]
    exact hz.1
  · intro t ht
    obtain ⟨hl,ha⟩ := hz.2 t ht
    refine items_bound ?_ (fun A hA => frame_bound hv (ha A hA))
    rwa [eval_add,eval_X,eval_one]

end Length

noncomputable def finiteBound (K : Type) (j : ℕ) : Polynomial ℕ :=
  Length.certificate j (21+4*Nat.card K) (C (Nat.card K))

noncomputable def rationalValueBound (j : ℕ) : Polynomial ℕ :=
  let r := Length.rank j
  let m := X * C j
  (6*m + 11) + (4*(r*r + 2*m*r) + 11)

noncomputable def rationalBound (j : ℕ) : Polynomial ℕ :=
  Length.certificate j 25 (rationalValueBound j)

theorem finite_length [Field K] [DecidableEq K] [Finite K] {c : Encoding.Code K}
    {s : Encoding.Bits} {z : Cert K j} (hc : check c j s z = true)
    (hz : ShortCert (fun _ => True) s.length z) :
    (encCert (encFinite K) j z).length ≤ (finiteBound K j).eval s.length := by
  refine Length.certificate_bound hc hz ?_ (Flat.finite_length_bound c)
  intro a _
  rw [eval_C]
  exact (length_encFinite_lt a).le

theorem rational_length {s : Encoding.Bits} {z : Cert ℚ j}
    (hc : check Encoding.rationals j s z = true) (hz : ShortCert (Small j s.length) s.length z) :
    (encCert encRat j z).length ≤ (rationalBound j).eval s.length := by
  refine Length.certificate_bound hc hz ?_ Flat.rational_length_bound
  intro a ha
  apply ((Flat.encRat_le_word a).trans ha).trans
  simp only [bits,Height.maxRank,rationalValueBound,Length.rank,eval_add,eval_mul,
    eval_pow,eval_X,eval_C,eval_ofNat]
  exact max_le (Nat.le_add_right _ _) (Nat.le_add_left _ _)

end TTOrder.Local
