module

public import TTOrderMachine.Resolve.Code

/-! A single extracted pivot supplies the block spaces, the minor
and the auxiliary cut tests. -/

@[expose] public section
namespace TTOrder.Resolve.Kit
open Queue Encoding RawBasis Product Module Finset

variable {K L F : Type} [Field K] [Field L] [DecidableEq L] [Field F] {c : Code K}
  {r : Reader c} {φ : K →+* L} {ψ : L →+* F} {e : L ↪ Encoding.Bits}
  (k : Kit r φ ψ e) {s : Encoding.Bits} {u : Input K} {j : ℕ}

abbrev ambient (φ : K →+* L) (ψ : L →+* F) (u : Input K) : Tensor F u.n :=
  fun x => ψ (φ (u.eval x))

theorem side_key {d : ℕ} (B : Finset (Fin d)) :
    side d ((Low.view d).key B) = B := by rw [Low.key_eq,Grouping.side_axes]

theorem certificate {d : ℕ} {n : Fin d → ℕ} (T : Tensor L n)
    (hc : ∃ C : Train L n (List.finRange d) 1,
      k.parse s = Flat.data C ∧ C.Bounded s.length ∧ C.eval = T)
    {X Y : Finset (Fin d)} {l t : Word} (hl : side d l = X) (ht : side d t = Y)
    {D : Prepare.Data L n X Y j} {hd : Disjoint X Y}
    (hz : FlatPivot.Represents (k.ext.find j (s,l,t)) D) (hv : D.Valid T hd)
    {H U : Finset (Finset (Fin d))} {A : Subalgebra F (Prepare.Mat F j)}
    (hf : UniformFamily (FlatAux.over ψ hv).V H U A) {B} (hb : B ∈ U)
    {O : FlatAux.Output L} {a : Auxiliary.Three F A}
    (ho : FlatAux.Realizes ψ O (FlatAux.over ψ hv) a) :
    ∃ o, Search.Correct (Selection.test hf B a.kind) ∅ B o ∧
      k.solve j s l t O ((Low.view d).key B) = word (Low.view d) o := by
  obtain ⟨C,he,hc,rfl⟩ := hc
  rw [solve,he]
  exact FlatAux.solve_correct k.ranker ψ C hc l t _ hl ht (side_key B) hz hv hf hb ho

structure Supplies (s : Encoding.Bits) (u : Input K) (l t : Word)
    {X Y : Finset (Fin u.d)} (P : Pivot (ambient φ ψ u) X Y j) : Prop where
  space : ∀ B, Disjoint X B → Disjoint Y B →
    Prepare.space ((k.provider.pull j (s,l,t,(Low.view u.d).key B,
      k.ext.find j (s,l,t))).map ψ.mapMatrix) = P.V B
  minor : ψ.mapMatrix (k.anchor.get j (s,l,t)) = P.minor
  aux : ∀ {H U : Finset (Finset (Fin u.d))} {A : Subalgebra F (Prepare.Mat F j)}
      (hf : UniformFamily P.V H U A) {B}, B ∈ U →
    ∀ {O : FlatAux.Output L} {a : Auxiliary.Three F A}, FlatAux.Realizes ψ O P a →
    ∃ o, Search.Correct (Selection.test hf B a.kind) ∅ B o ∧
      k.solve j s l t O ((Low.view u.d).key B) = word (Low.view u.d) o

theorem access (hu : Input.decode r s = some u) (l t : Word) {X Y : Finset (Fin u.d)}
    (hl : side u.d l = X) (ht : side u.d t = Y)
    (hd : Disjoint X Y) (hj : j ≤ 5) (hr : j ≤ partialRank (ambient φ ψ u) X Y) :
    ∃ P : Pivot (ambient φ ψ u) X Y j, k.Supplies s u l t P := by
  subst X Y
  obtain ⟨D,hz,hv⟩ := k.ext.correct j hj hu l t hd hr
  refine ⟨FlatAux.over ψ hv,?_,k.anchor.extended j hu l t hd D hz hv,?_⟩
  · intro B hx hy
    have h := k.provider.extended j hu l t ((Low.view u.d).key B) hd
      (by rwa [side_key]) (by rwa [side_key]) D hz hv
    rw [side_key] at h
    exact h
  · intro H U A hf B hb O a ho
    apply k.certificate (fun x => φ (u.eval x)) _ rfl rfl hz hv hf hb ho
    exact ⟨Six.lift φ u.train,k.data hu,fun i hi => by
      rw [Six.bonds]; exact (Input.read_bounds r hu).2.2.2.1 i hi,Six.eval φ _⟩

end TTOrder.Resolve.Kit
