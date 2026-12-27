module

public import TTOrder.Cost.RawBasis.Select
public import TTOrder.Cost.Local.Equations

/-! Ordered keys for a lifted state. A dense vector can be read as a
state by a linear map, even when the vector was not produced by a sweep. -/

@[expose] public section
namespace TTOrder.RawBasis

open Local Oracle
variable {K : Type} [Field K] {j m p q : ℕ}

abbrev Key (j : ℕ) := Perm j × List ℕ

noncomputable def keys (j p : ℕ) : List (Key j) :=
  (perms j).flatMap fun s => (tuples j p).map fun x => (s,x)

theorem keys_mem (x : Key j) :
    x ∈ keys j p ↔ ∃ y : LiftIndex j p, (y.1,key y.2) = x := by
  rcases x with ⟨s,u⟩
  simp [keys,perms,mem_tuples,Prod.exists]

theorem keys_size (j p : ℕ) : (keys j p).length = j.factorial*p^j := by
  have h : (tuples j p).length = p^j := by
    simpa using (sum_tuples (j := j) (n := p) (fun _ => (1 : ℕ)))
  simp [keys,List.length_flatMap,h,perms,Fintype.card_perm,Perm]

def locate {Y : Type} [Inhabited Y] [DecidableEq Y] (L : List Y) (x : Y) : ℕ :=
  ((List.range L.length).filter (fun i => decide (L.getD i default = x))).getD 0 0

theorem locate_spec {Y : Type} [Inhabited Y] [DecidableEq Y] {L : List Y} {x : Y}
    (h : x ∈ L) : locate L x < L.length ∧ L.getD (locate L x) default = x := by
  let t := (List.range L.length).filter (fun i => decide (L.getD i default = x))
  have he : ∀ i, i ∈ t ↔ i < L.length ∧ L.getD i default = x := by simp [t]
  have hh : locate L x ∈ t := by
    obtain ⟨i,hi⟩ := List.mem_iff_get.mp h
    have hm : i.val ∈ t := (he _).mpr ⟨i.isLt, by simpa [List.getD_eq_getElem?_getD] using hi⟩
    change t.getD 0 0 ∈ t
    revert hm
    cases t with
    | nil => simp
    | cons a l => simp
  exact (he _).mp hh

noncomputable def read (p : ℕ) (v : List K) (x : Key j) : K :=
  v.getD (locate (keys j p) x) 0

noncomputable def indexOf (x : LiftIndex j p) : Fin (keys j p).length :=
  ⟨locate (keys j p) (x.1,key x.2),(locate_spec ((keys_mem _).mpr ⟨x,rfl⟩)).1⟩

noncomputable def project (K : Type) [Field K] (j p : ℕ) :
    (Fin (keys j p).length → K) →ₗ[K] LiftState K j p where
  toFun v x := v (indexOf x)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

noncomputable def state (j p : ℕ) (v : List K) : LiftState K j p :=
  project K j p (view _ v)

theorem tabulate (f : Key j → K) (x : LiftIndex j p) :
    state j p ((keys j p).map f) x = f (x.1,key x.2) := by
  have h := locate_spec ((keys_mem (p := p) (x.1,key x.2)).mpr ⟨x,rfl⟩)
  change ((keys j p).map f).getD (locate (keys j p) (x.1,key x.2)) 0 = _
  simp [List.getD_eq_getElem?_getD,h.1] at h ⊢
  rw [h]

noncomputable def advance (g : Flat.Block K) (l : Bool) (z : List ℕ) (v : List K)
    (x : Key j) :=
  ((tuples j g.2.2.1).map fun y =>
    product g l z x.1 x.2 y * read g.2.2.1 v (x.1,y)).sum

noncomputable def push (j : ℕ) (g : Flat.Block K) (l : Bool) (z : List ℕ) (v : List K) :=
  (keys j g.2.1).map (advance g l z v)

theorem push_eq (G : Encoding.Core K m p q) (l : Bool) (z : Fin j → Fin m) (v : List K) :
    state j p (push j (Flat.block G) l (key z) v) = move G l z (state j q v) := by
  funext x
  rw [push,show (Flat.block G).2.1 = p from rfl,tabulate,advance,
    show (Flat.block G).2.2.1 = q from rfl,sum_tuples]
  simp only [product_value,move,LinearMap.coe_mk,AddHom.coe_mk]
  rfl

end TTOrder.RawBasis
