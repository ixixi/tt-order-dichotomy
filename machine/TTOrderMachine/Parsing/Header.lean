module

public import TTOrderMachine.Parsing.Word
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain

/-! Every declared size is capped at the input length before conversion
to unary. A genuine header is unchanged because every entry is explicit. -/

@[expose] public section
namespace TTOrder.Parsing

open Encoding Cslib.Encoding Turing.MultiTapeTM ComputableInPolyTime

variable {K X : Type} {c : Code K} {e : K ↪ Bits} {d : X ↪ Bits}

abbrev Shape := ℕ × ℕ × ℕ
abbrev encShape : Shape ↪ Bits := encProd encUnary (encProd encUnary encUnary)

def shape (a : Flat.Block K) : Shape := (a.1,a.2.1,a.2.2.1)

def combine (m w : List ℕ) : List Shape := m.zip ((1 :: w).zip (w ++ [1]))

def sizes (N k : ℕ) (s : Bits) : List ℕ := (natural.many k s).map (min N)

def fields (N k : ℕ) (s : Bits) : List Shape × Bits :=
  let t := natural.rest^[k] s
  (combine (sizes N k s) (sizes N (k-1) t),natural.rest^[k-1] t)

def split (s : Bits) : List Shape × Bits :=
  fields s.length (min s.length (natural.get s)) (natural.rest s)

private theorem combine_time {m w : X → List ℕ}
    (hm : ComputableInPolyTime m d (encList encUnary))
    (hw : ComputableInPolyTime w d (encList encUnary)) :
    ComputableInPolyTime (fun p => combine (m p) (w p)) d (encList encShape) :=
  let hl := (cons encUnary).comp ((const 1).prod hw)
  let hr := (listAppend encUnary).comp (hw.prod (const [1]))
  let hz := (zip encUnary encUnary).comp (hl.prod hr)
  (zip encUnary _).comp (hm.prod hz)

private theorem sizes_time {N k : X → ℕ} {s : X → Bits}
    (hn : ComputableInPolyTime N d encUnary) (hk : ComputableInPolyTime k d encUnary)
    (hs : ComputableInPolyTime s d encBits) :
    ComputableInPolyTime (fun p => sizes (N p) (k p) (s p)) d (encList encUnary) :=
  mapWithInput (f := fun p a => min (N p) a) (natural_fast.many hk hs)
    (binary_min_unary' (hn.comp (fst d encNat)) (snd d encNat))

theorem split_time :
    ComputableInPolyTime split encBits (encProd (encList encShape) encBits) := by
  have hk := binary_min_unary' length_bits natural_fast.get
  have ht := natural_fast.skip hk natural_fast.rest
  have hw := unary_sub' hk (const 1)
  have hm := sizes_time length_bits hk natural_fast.rest
  have hq := sizes_time length_bits hw ht
  exact (combine_time hm hq).prod (natural_fast.skip hw ht)

private theorem sizes_words {N : ℕ} (l : List ℕ) (s : Bits) (h : ∀ a ∈ l, a ≤ N) :
    sizes N l.length (l.flatMap naturals.put ++ s) = l := by
  rw [sizes,natural.many_words]
  exact (List.map_congr_left (g := id) fun a ha => min_eq_right (h a ha)).trans (List.map_id _)

theorem split_words (m w : List ℕ) (t : Bits) {s : Bits}
    (hs : s = naturals.put m.length ++ m.flatMap naturals.put ++ w.flatMap naturals.put ++ t)
    (hw : w.length = m.length - 1) (hd : m.length ≤ s.length)
    (hm : ∀ a ∈ m, a ≤ s.length) (hb : ∀ a ∈ w, a ≤ s.length) :
    split s = (combine m w,t) := by
  have he : s = naturals.put m.length ++
      (m.flatMap naturals.put ++ (w.flatMap naturals.put ++ t)) := by
    rw [hs,List.append_assoc,List.append_assoc]
  unfold split
  rw [congrArg natural.get he,congrArg natural.rest he,natural.head,natural.tail,
    min_eq_right hd,fields,natural.after_words,← hw,sizes_words _ _ hm]
  dsimp only
  rw [sizes_words _ _ hb,
    natural.after_words]

theorem link_shapes (u : Flat.Data K) (hu : Flat.legal u = true) :
    combine (u.map Prod.fst) (u.map (fun a => a.2.2.1)).dropLast = u.map shape := by
  have hq : (u.map (fun a => a.2.2.1)).dropLast ++ [1] = u.map (fun a => a.2.2.1) := by
    obtain ⟨x,rfl⟩ := Flat.from_legal _ hu
    rw [Flat.bonds]
    exact rights_last _ (List.ne_nil_iff_length_pos.mpr (by simpa using x.nonempty))
  have hp : 1 :: (u.map (fun a => a.2.2.1)).dropLast = u.map (fun a => a.2.1) := by
    simp only [Flat.legal,Bool.and_eq_true,decide_eq_true_eq] at hu
    apply List.append_cancel_right (bs := [1])
    rw [hu.2,List.cons_append,hq]
  rw [combine,hp,hq]
  clear hu hp hq
  induction u with
  | nil => rfl
  | cons a u ih => simp only [List.map_cons,List.zip_cons_cons,ih,shape]

theorem split_write (c : Code K) (u : Flat.Data K) (hu : Flat.legal u = true) :
    split (Flat.write c u) = (u.map shape,u.flatMap fun a => a.2.2.2.flatMap c.put) := by
  let s := Flat.write c u
  have hd : u.length ≤ s.length := by
    have := word_count (fun a : Flat.Block K => natCode_pos a.1) u
    simp only [s,Flat.write,List.length_append]
    omega
  have hb (a : Flat.Block K) (ha : a ∈ u) : a.1 ≤ s.length ∧ a.2.2.1 ≤ s.length := by
    have hl : u.all Flat.sane = true := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hu).1).2
    have hx := List.all_eq_true.mp hl a ha
    simp only [Flat.sane,Bool.and_eq_true,decide_eq_true_eq] at hx
    obtain ⟨⟨⟨hm,hp⟩,hq⟩,he⟩ := hx
    have hi : a.1*a.2.1*a.2.2.1 ≤ s.length := by
      rw [← he]
      apply (word_count c.pos _).trans
      apply (word_bound (fun b => b.2.2.2.flatMap c.put) ha).trans
      unfold s
      rw [Flat.write,List.length_append]
      exact Nat.le_add_left _ _
    exact ⟨(Nat.le_mul_of_pos_right _ hp).trans ((Nat.le_mul_of_pos_right _ hq).trans hi),
      (Nat.le_mul_of_pos_left _ (Nat.mul_pos hm hp)).trans hi⟩
  rw [← link_shapes u hu]
  apply split_words
  · simp only [List.length_map,List.flatMap_map,naturals,Flat.write]
  · rw [List.length_dropLast,List.length_map,List.length_map]
  · rwa [List.length_map]
  · intro m hm
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hm
    exact (hb a ha).1
  · intro q hq
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp (List.mem_of_mem_dropLast hq)
    exact (hb a ha).2

end TTOrder.Parsing
