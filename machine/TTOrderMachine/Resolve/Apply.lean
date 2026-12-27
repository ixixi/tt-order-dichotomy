module

public import TTOrderMachine.Resolve.Access

/-! Correctness of a large-family row, including the dimension test. -/

@[expose] public section
namespace TTOrder.Resolve.Kit
open Queue Encoding RawBasis Product Module Finset

variable {K L F : Type} [Field K] [Field L] [DecidableEq L] [Field F] {c : Code K}
  {r : Reader c} {φ : K →+* L} {ψ : L →+* F} {e : L ↪ Encoding.Bits}
  (k : Kit r φ ψ e) {s : Encoding.Bits} {u : Input K} {j : ℕ}

variable [Infinite F] {X Y S J H : Finset (Fin u.d)} {t l : Word}
  {m : Search.Memo (Fin u.d)} {M : Store} {f : Prepare.Values (Fin u.d)}
  {q : ℕ} {U : Batch}
  {P : Pivot (ambient φ ψ u) (outer (ambient φ ψ u) X Y S) Sᶜ (cutRank (ambient φ ψ u) S)}
  {A : Subalgebra F (Prepare.Mat F (cutRank (ambient φ ψ u) S))}
  {G : Finset (Finset (Fin u.d))}

variable (ht : (ambient φ ψ u) ≠ 0) (single : ∀ i j, SameComponent (ambient φ ψ u) i j)
  (hw : Witness (ambient φ ψ u) X Y S) (hj : J ⊆ X) (hm : Decoded (Low.view u.d) (ambient φ ψ u) M (S \ J).card m f)
  {k}
include ht single hw hj hm

theorem Supplies.rated (h : k.Supplies s u l t P)
    (hf : UniformFamily P.V (family (ambient φ ψ u) X Y S) G A)
    {xs : List (Prepare.Mat L (cutRank (ambient φ ψ u) S))}
    (hs : Prepare.space (xs.map ψ.mapMatrix) = A.toSubmodule)
    (hi : LinearIndependent F (xs.map ψ.mapMatrix).get)
    (hd : finrank F A ≤ 3) :
    Rated (Low.view u.d) hf m (k.rows (cutRank (ambient φ ψ u) S) s l t M xs (finrank F A)) := by
  by_cases h₂ : finrank F A = 2
  · obtain ⟨cs,hcs,hχ⟩ := FlatChars.coeffs_perm ψ k.exactRoots k.closed hs h₂
    obtain ⟨w,hp,he⟩ := FlatChars.perm_map hcs
    simp only [rows,ite_eq_left (decide_eq_true h₂)]
    apply rated_two h₂ w cs (hp.length_eq.trans_le (Characters.length_chars _ h₂))
      (fun χ => hp.mem_iff.mpr (Characters.mem_chars _ h₂ χ)) he
    · intro B hb
      exact slot_read ht single hw hj hm hb h₂
    intro B hb χ
    exact slot_search ht single hw hj hd hm hb h₂
      (h.aux hf hb (FlatRealize.plus2_spec ψ P h.minor hs hi χ h₂ (hχ χ)))
  · have h₃ : finrank F A = 3 := by
      have hmin : 2 ≤ finrank F A := hf.lower
      omega
    simp only [rows,ite_eq_right (mt of_decide_eq_true h₂)]
    apply rated_three h₃
    intro B hb
    exact slot_search ht single hw hj hd hm hb trivial
      (h.aux hf hb (FlatRealize.regular3_spec ψ P h.minor hs hi h₃))

theorem Supplies.result (h : k.Supplies s u l t P)
    (hn : Window.NoSingle (ambient φ ψ u) J S) (hl : Lists U (Low.view u.d) (family (ambient φ ψ u) X Y S))
    (hU : 177 ≤ (family (ambient φ ψ u) X Y S).card) :
    ∃ b, Search.Rule (ambient φ ψ u) m J H S q b ∧
      Match (Low.view u.d) (ambient φ ψ u) J (k.process (cutRank (ambient φ ψ u) S) s l t M ((Low.view u.d).key S) U) b := by
  let j := cutRank (ambient φ ψ u) S
  let x := fun b => k.provider.pull j (s,l,t,b,k.ext.find j (s,l,t))
  have hx : ∀ B ∈ family (ambient φ ψ u) X Y S, Prepare.space ((x ((Low.view u.d).key B)).map ψ.mapMatrix) = P.V B :=
    fun B hb => h.space B (hw.tight hb).left (hw.tight hb).right.symm
  obtain ⟨G,A,hg,hf,hs,hi,he⟩ := FlatSelect.uniform ψ (Low.view u.d) hl hx hw.good hU
    (fun B _ => P.identity_mem B) (fun _ hb => hw.dimension P single (by omega) hb)
    (fun _ hb _ hE hne => P.commute_space (hw.tight hb) (hw.tight hE)
      (blocks_disjoint hb hE hne))
  change (k.select j s l t U).2.2 = finrank F A at he
  unfold process
  dsimp only
  rw [he]
  split
  · next h₄ =>
      exact ⟨_,.reject hw hj hn hf (of_decide_eq_true h₄),halt_match⟩
  · next h₄ =>
      have hd : finrank F A ≤ 3 := by simp at h₄; omega
      exact (h.rated ht single hw hj hm hf hs hi hd).instruction hg hw hj hn hd

end TTOrder.Resolve.Kit
