module

public import TTOrder.Cost.Fixed.Codec.Train
public import TTOrder.Cost.ClockBits.Reindex

/-! Serialization followed by decoding returns exactly the tensor of
the fixed alphabet word in the supplied order. No external promise
about the decoded coefficients is used. -/

@[expose] public section
namespace TTOrder.Fixed

variable {K I : Type} [Field K] {c : Encoding.Code K} {D W : ℕ} [NeZero W]

theorem Codec.from_tape (c : Encoding.Code K) (v : Tape I D W) (hv : 2 ≤ v.length) :
    ∃ C : Train K (fun _ : I => D) (axes v) 1,
      C.Deterministic ∧ (∀ j, C.bond j = if 0 < j ∧ j < v.length then W else 1) ∧
      C.eval = tensor K v ∧ Encoding.encode c C = pack c (v.map Prod.snd) := by
  obtain ⟨⟨a,f⟩,l,rfl⟩ := List.exists_cons_of_ne_nil
    (List.ne_nil_iff_length_pos.mpr (by omega : 0 < v.length))
  have h : l ≠ [] := by rintro rfl; simp at hv
  have hs : ∃ (u : Tape I D W) (b : I) (g : Letter D W), l = u ++ [(b,g)] :=
    ⟨l.dropLast,(l.getLast h).1,(l.getLast h).2,(List.dropLast_append_getLast h).symm⟩
  obtain ⟨u,b,g,rfl⟩ := hs
  have he : axes ((a,f)::(u++[(b,g)])) = a :: (axes u ++ [b]) := by simp [axes]
  rw [he]
  simp only [axes,List.map_cons,List.map_append,List.map_nil,List.length_cons,List.length_append,
    List.length_nil]
  exact ⟨Codec.make K a f u b g,Codec.deterministic K a f u b g,Codec.bond K a f u b g,
    Codec.eval K a f u b g,Codec.encode c a f u b g⟩

theorem Codec.from_list (c : Encoding.Code K) (u : List (Letter D W)) (hu : 2 ≤ u.length) :
    ∃ C : Train K (fun _ : Fin u.length => D) (List.finRange u.length) 1,
      C.Deterministic ∧ (∀ j, C.bond j = if 0 < j ∧ j < u.length then W else 1) ∧
      C.eval = checkTensor K u ∧ Encoding.encode c C = pack c u := by
  have hl : (tag u).length = u.length := by simp [tag]
  have h := Codec.from_tape c (tag u) (by omega)
  rw [axes_tag,hl,tag_data] at h
  exact h

variable [NeZero D]

theorem decode_pack (r : Encoding.Reader c) (u : List (Letter D W)) (hu : 2 ≤ u.length) :
    ∃ X : Encoding.Input K, Encoding.Input.decode r (pack c u) = some X ∧
      (∀ i, X.n i = D) ∧ X.train.Deterministic ∧
      (∀ j, X.train.bond j = if 0 < j ∧ j < X.d then W else 1) ∧
      ∃ e : Fin X.d ≃ Fin u.length, (List.finRange X.d).map e = List.finRange u.length ∧
        ∃ he : ∀ j, X.n j = (fun _ : Fin u.length => D) (e j),
          ∀ x, X.eval (Encoding.reindex (n := fun _ => D) e he x) = checkTensor K u x := by
  obtain ⟨C,hd,hb,ht,hc⟩ := Codec.from_list c u hu
  have hp (j : ℕ) (_ : j ≤ u.length) : 0 < C.bond j := by
    rw [hb]
    split
    · exact NeZero.pos W
    · exact Nat.one_pos
  let X : Encoding.Input K := ⟨u.length,fun _ => D,C,by omega,fun _ => NeZero.pos _,hp⟩
  refine ⟨X,(Encoding.Input.decode_iff r).mpr hc.symm,fun _ => rfl,hd,hb,
    Equiv.refl _,?_,fun _ => rfl,?_⟩
  · simp [X]
  · exact fun x => congrFun ht x

theorem accepts_pack (r : Encoding.Reader c) (u : List (Letter D W)) (hu : 2 ≤ u.length)
    (b : ℕ) :
    Encoding.Accepts r b (pack c u) ↔ HasOrder (checkTensor K u) b := by
  obtain ⟨X,hx,_,_,_,e,_,he,ht⟩ := decode_pack r u hu
  exact (Encoding.accepts_iff_of_decode r hx b).trans
    (Encoding.hasOrder_reindex e he ht b)

end TTOrder.Fixed
