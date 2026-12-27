module

public import TTOrder.Cost.Local.Produce

/-! Assemble a certificate for all the cuts of a single order. -/

@[expose] public section
namespace TTOrder.Local

open Encoding
variable {K : Type} [Field K] [DecidableEq K] {c : Code K} {s : Bits}
  {b : ℕ} {P : K → Prop}

theorem full (r : Reader c) (hb : 1 ≤ b)
    (h : Accepts r b s)
    (short : ∀ (X : Input K), Input.decode r s = some X → ∀ S,
      cutRank X.eval S ≤ b → Certified P X.train S (b+1)) :
    ∃ z, check c (b+1) s z = true ∧ ShortCert P s.length z := by
  obtain ⟨X,hx,w,hw⟩ := h
  obtain ⟨hd,hn,_,hW,_⟩ := Input.read_bounds r hx
  have hl := List.toFinset_card_of_nodup hw.1
  rw [hw.2.1,Finset.card_univ,Fintype.card_fin] at hl
  have hwalk := (walk_univ_iff X.eval hb).mpr hw
  have all (i : Fin (X.d+1)) : ∃ t : List (Raw K (b+1)),
      sweep (Flat.data X.train) ((w.map Fin.val).take i.val) t = true ∧
        t.length ≤ s.length+1 ∧ ∀ R ∈ t, Limits P s.length R := by
    rw [← List.map_take]
    apply produce_cut X _ b _ (fun a ha => (hW a ha).2) hn hd
    apply short X hx
    simpa only [cutAt,Finset.empty_union] using
      hwalk.2.2.2 i.val (hl ▸ Nat.le_of_lt_succ i.isLt)
  choose f hf ha ht using all
  refine ⟨(Flat.data X.train,w.map Fin.val,List.ofFn f),?_,?_⟩
  · have he : Flat.write c (Flat.data X.train) = s :=
      (Flat.write_data c _).trans ((Input.decode_iff r).mp hx).symm
    simp only [check,Flat.legal_data,he,decide_true,Flat.length,List.length_finRange,
      Fixed.valid_encode w hw.1 hw.2.1,List.length_ofFn,Bool.true_and,List.all_eq_true,
      List.mem_range]
    intro i hi
    rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem (by simpa only [List.length_ofFn] using hi),Option.getD_some,List.getElem_ofFn]
    exact hf ⟨i,hi⟩
  · refine ⟨by simpa only [List.length_ofFn] using Nat.succ_le_succ hd,?_⟩
    intro t h
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp h
    exact ⟨ha i,ht i⟩

theorem rational_full (hb : 1 ≤ b) (h : Accepts ratReader b s) :
    ∃ z, check rationals (b+1) s z = true ∧ ShortCert (Small (b+1) s.length) s.length z :=
  full ratReader hb h (fun _ hx S => (rational_on_bits hx S b).mpr)

theorem field_full (r : Reader c) (hb : 1 ≤ b) (h : Accepts r b s) :
    ∃ z, check c (b+1) s z = true ∧ ShortCert (fun _ => True) s.length z :=
  full r hb h (fun X _ S =>
    (certified_iff (fun _ => True) X.train S b (List.nodup_finRange _)
      (fun i => ⟨0,X.positive i⟩) (throughout_trivial _ _ _ (fun _ => trivial))).mpr)

end TTOrder.Local
