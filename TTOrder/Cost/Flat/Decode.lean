module

public import TTOrder.Cost.Flat.Basic

/-! Recovering a train from raw core lists. The check includes the
outer dimensions even for a list consisting of a single core. -/

@[expose] public section
namespace TTOrder.Flat

open Encoding
variable {K I : Type} {m p q : ℕ} {n : I → ℕ} {w : List I}

theorem exists_core (l : List K) (h : l.length = m*p*q) :
    ∃ G : Core K m p q, entries G = l := by
  let G : Core K m p q := fun x => Matrix.of fun i j =>
    l[(index x i j).val]'(h.symm ▸ (index x i j).isLt)
  refine ⟨G,?_⟩
  unfold entries
  apply List.ext_getElem
  · rw [List.length_ofFn,h]
  · intro t ht ht'
    simp only [List.getElem_ofFn,G,Matrix.of_apply,index,Prod.mk.eta,
      Equiv.apply_symm_apply]

theorem restore (u : Data K) (hs : u.all sane = true)
    (hn : u.map Prod.fst = w.map n)
    (ha : u.map (fun a => a.2.1) ++ [1] = p :: u.map (fun a => a.2.2.1)) :
    ∃ C : Train K n w p, data C = u ∧ (∀ i ∈ w, 0 < n i) ∧
      ∀ t ≤ w.length, 0 < C.bond t := by
  induction w generalizing u p with
  | nil =>
    have hu := List.eq_nil_of_map_eq_nil hn
    subst u
    simp at ha
    subst p
    refine ⟨.nil,rfl,by simp,?_⟩
    intro t _
    cases t <;> simp [Train.bond]
  | cons i w ih =>
    cases u with
    | nil => simp at hn
    | cons a u =>
      obtain ⟨m,r,q,l⟩ := a
      simp only [List.map_cons,List.cons.injEq] at hn
      simp only [List.map_cons,List.cons_append,List.cons.injEq] at ha
      obtain ⟨rfl,ha⟩ := ha
      obtain ⟨rfl,hn⟩ := hn
      simp only [List.all_cons,sane,Bool.and_eq_true,decide_eq_true_eq] at hs
      obtain ⟨⟨⟨⟨hm,hr⟩,_⟩,hl⟩,hu⟩ := hs
      obtain ⟨G,hG⟩ := exists_core l hl
      obtain ⟨C,hC,hpos,hb⟩ := ih u hu hn ha
      refine ⟨.cons G C,by simp [data,block,hG,hC],?_,?_⟩
      · simpa using And.intro hm hpos
      · rintro (_|t) ht
        · exact hr
        · rw [Train.bond]
          exact hb t (Nat.le_of_succ_le_succ ht)

theorem from_legal (u : Data K) (h : legal u = true) :
    ∃ X : Input K, data X.train = u := by
  simp only [legal,Bool.and_eq_true,decide_eq_true_eq] at h
  let n : Fin u.length → ℕ := fun i => (u.get i).1
  have he : u.map Prod.fst = (List.finRange u.length).map n := by
    apply List.ext_getElem <;> simp [n]
  obtain ⟨C,hC,hn,hb⟩ := restore u h.1.2 he h.2
  exact ⟨⟨u.length,n,C,h.1.1,fun i => hn i (List.mem_finRange i),by simpa only [List.length_finRange] using hb⟩,hC⟩

theorem decode_iff {c : Code K} (r : Reader c) (s : Bits) (u : Data K) :
    (legal u = true ∧ write c u = s) ↔
      ∃ X : Input K, Input.decode r s = some X ∧ data X.train = u := by
  constructor
  · rintro ⟨h,rfl⟩
    obtain ⟨X,rfl⟩ := from_legal u h
    exact ⟨X,(Input.decode_iff r).mpr (write_data c _),rfl⟩
  · rintro ⟨X,h,rfl⟩
    exact ⟨legal_data X,(write_data c _).trans ((Input.decode_iff r).mp h).symm⟩

end TTOrder.Flat
