module

public import TTOrder.Cost.FlatFactor.Sweep
public import TTOrder.Cost.ClockBits.Reindex

/-! The threshold-one sweep supplies a joint physical assignment. The
output axes are numbered in the supplied order restricted to the chosen
set, so positions translate back by a single lookup. -/

@[expose] public section
namespace TTOrder.FlatFactor

open Encoding
variable {K : Type} [Field K] {c : Code K} {X : Input K} {d : ℕ}
  {n : Fin d → ℕ} {P : List K → K → Prop} {ok : Check K}

def point (find : FlatBuild.Finder) := (find []).2.map fun z => z.getD 0 0

theorem point_spec {T : Tensor K n} {f : FlatBuild.Finder}
    (hf : FlatBuild.Finds T 1 f) (ht : T ≠ 0) :
    ∃ a : Coord n, T a ≠ 0 ∧ point f = (List.finRange d).map fun i => (a i).val := by
  obtain ⟨he,hu⟩ := hf []
  rw [min_eq_right (cutRank_pos ht _)] at he
  rw [he] at hu
  obtain ⟨u,hu,hd⟩ := hu
  refine ⟨fun i => u i 0,?_,?_⟩
  · rw [Matrix.det_fin_one,Fixed.values,Matrix.of_apply] at hd
    have he : Fixed.pick (RawBasis.side d []) u 0 0 = fun i => u i 0 := by
      funext i; simp [Fixed.pick]
    rwa [he] at hd
  · rw [point,hu,Labelled.label,List.map_map]
    exact List.map_congr_left fun i _ => Local.digit (u i) 0

def names (C : Finset (Fin d)) := (List.finRange d).filter fun i => decide (i ∈ C)

theorem names_mem (C : Finset (Fin d)) (i : Fin d) : i ∈ names C ↔ i ∈ C := by
  simp [names]

def Reencoded (r : Reader c) (X : Input K) (a : Coord X.n) (C : Finset (Fin X.d))
    (s : Bits) : Prop :=
  ∃ Y : Input K, ∃ e : Fin Y.d ≃ ↥C, ∃ h : ∀ j, Y.n j = X.n (e j).val,
    Input.decode r s = some Y ∧ (List.finRange Y.d).map (fun i => (e i).val) = names C ∧
      ∀ x : Coord (fun i : ↥C => X.n i), Y.eval (reindex e h x) = factorOn X.eval a C x

theorem decode_aux (r : Reader c) (a : Coord X.n) {C : Finset (Fin X.d)}
    (hc : C.Nonempty) (u : List ↥C) (hu : u.map Subtype.val = names C)
    (D : Train K X.n (u.map Subtype.val) 1) (hd : Positive D)
    (he : ∀ x, D.run x = X.train.run (patch C x a)) :
    Reencoded r X a C (encode c D) := by
  have hmem (i : ↥C) : i ∈ u := by
    obtain ⟨j,hj,h⟩ := List.mem_map.mp (show i.val ∈ u.map Subtype.val by
      rw [hu]; exact (names_mem C _).mpr i.property)
    exact Subtype.ext h ▸ hj
  have hn : u ≠ [] := by
    obtain ⟨i,hi⟩ := hc
    exact List.ne_nil_of_mem (hmem ⟨i,hi⟩)
  have hdup : u.Nodup :=
    List.Nodup.of_map Subtype.val (hu.symm ▸ (List.nodup_finRange _).filter _)
  have hall : u.toFinset = Finset.univ :=
    Finset.eq_univ_of_forall fun i => List.mem_toFinset.mpr (hmem i)
  let E := rename Subtype.val u D
  have hb (t) (ht : t ≤ u.length) : 0 < E.bond t := by
    rw [show E = _ from rfl,(rename_data Subtype.val u D).2.2 t]
    exact hd _ (by simpa)
  obtain ⟨Y,e,h,ho,hy,_,hx⟩ := decode_order r E hn hdup hall (fun _ => X.positive _) hb
  rw [show E = _ from rfl,rename_encode] at hy
  refine ⟨Y,e,h,hy,?_,?_⟩
  · rw [← hu,← ho,List.map_map]; rfl
  intro x
  let y : Coord X.n := fun i => if h : i ∈ C then x ⟨i,h⟩ else a i
  have hxy : (fun i : ↥C => y i) = x := by funext i; simp [y,i.property]
  have hp : patch C y a = y := by
    funext i
    by_cases hi : i ∈ C <;> simp [patch,y,hi]
  rw [hx,Train.eval,← hxy,show E = _ from rfl,rename_run,he,hp,hxy]
  rfl

theorem decode_factor (r : Reader c) (a : Coord X.n) {C : Finset (Fin X.d)}
    (hc : C.Nonempty) (D : Train K X.n (names C) 1) (hd : Positive D)
    (he : ∀ x, D.run x = X.train.run (patch C x a)) :
    Reencoded r X a C (encode c D) := by
  let u := (names C).attachWith (· ∈ C) fun i hi => (names_mem C i).mp hi
  have hu : u.map Subtype.val = names C := List.attachWith_map_subtype_val _
  exact (show ∀ (w : List (Fin X.d)), u.map Subtype.val = w →
    ∀ D : Train K X.n w 1, Positive D → (∀ x, D.run x = X.train.run (patch C x a)) →
      Reencoded r X a C (encode c D) by
        rintro _ rfl D
        exact decode_aux r a hc u hu D) _ hu D hd he

theorem run_spec (r : Reader c) {s : Bits} (hx : Input.decode r s = some X)
    (a : Coord X.n) {C : Finset (Fin X.d)} (hc : C.Nonempty)
    {J : List ℕ} (hj : ∀ i : Fin X.d, i.val ∈ J ↔ i ∈ C)
    (hp : Closed P) (hg : Safe ok P (coefficients X.train) s.length) :
    Reencoded r X a C (Flat.write c (run ok (Flat.data X.train)
      ((List.finRange X.d).map fun i => (a i).val) J)) := by
  obtain ⟨hN,hm,_,hw,_⟩ := Input.read_bounds r hx
  have hn : names C ≠ [] := by
    obtain ⟨i,hi⟩ := hc
    exact List.ne_nil_of_mem ((names_mem C i).mpr hi)
  have h := sweep_spec hp (X.nonempty.trans_le hN) hm a C X.train hw hg
  obtain ⟨D,hD,hd,he⟩ := h.train hn Nat.zero_lt_one
  rw [run,marked_eq X a C hj,← hD,Flat.write_data]
  exact decode_factor r a hc D hd he

end TTOrder.FlatFactor
