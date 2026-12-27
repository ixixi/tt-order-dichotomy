module

public import TTOrder.Cost.FlatPivot
public import TTOrder.Cost.Prepare.Classifier

/-! A channel row consists of one bond vector for each pivot entry.
A block axis uses a common varying physical coordinate. At every other
axis the two boundary flags and the stored pivot label fix the weights. -/

@[expose] public section
namespace TTOrder.FlatChannels

open RawBasis Encoding Local
open Prepare (Slot Channel route)

variable {K : Type} [Field K] {j p q m : ℕ}

abbrev Key := (ℕ × ℕ) × ℕ
abbrev Layer (K : Type) := Flat.Block K × Partial.Mode × Bool × Partial.Symbol K

def keys (j p : ℕ) : List Key :=
  ((List.range j) ×ˢ (List.range j)) ×ˢ (List.range p)

def key (x : Slot j p) : Key := ((x.1.1.val,x.1.2.val),x.2.val)

theorem keys_mem (x : Key) :
    x ∈ keys j p ↔ ∃ y : Slot j p, key y = x := by
  rcases x with ⟨⟨a,b⟩,i⟩
  simp only [keys,List.mem_product,List.mem_range]
  constructor
  · rintro ⟨⟨ha,hb⟩,hi⟩
    exact ⟨((⟨a,ha⟩,⟨b,hb⟩),⟨i,hi⟩),rfl⟩
  · rintro ⟨⟨⟨u,v⟩,r⟩,he⟩
    simp only [key,Prod.mk.injEq] at he
    obtain ⟨⟨rfl,rfl⟩,rfl⟩ := he
    exact ⟨⟨u.isLt,v.isLt⟩,r.isLt⟩

theorem keys_size (j p : ℕ) : (keys j p).length = j*j*p := by
  simp [keys,List.length_product]

def read (j p : ℕ) (v : List K) (x : Key) : K :=
  v.getD (locate (keys j p) x) 0

def indexOf (x : Slot j p) : Fin (keys j p).length :=
  ⟨locate (keys j p) (key x),(locate_spec ((keys_mem _).mpr ⟨x,rfl⟩)).1⟩

def project (K : Type) [Field K] (j p : ℕ) :
    (Fin (keys j p).length → K) →ₗ[K] Prepare.Vector K j p where
  toFun v x := v (FlatChannels.indexOf x)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def state (j p : ℕ) (v : List K) : Prepare.Vector K j p :=
  project K j p (view _ v)

theorem tabulate (f : Key → K) (x : Slot j p) :
    state j p ((keys j p).map f) x = f (key x) := by
  have h := locate_spec ((keys_mem (p := p) (j := j) (key x)).mpr ⟨x,rfl⟩)
  change ((keys j p).map f).getD (locate (keys j p) (key x)) 0 = _
  simp [List.getD_eq_getElem?_getD,h.1] at h ⊢
  rw [h]

def probe (j : ℕ) (l : Partial.Mode) (h : Bool) (z : Partial.Symbol K) (x a b k : ℕ) : K :=
  if !l.1 && !l.2 && h then if decide (k = x) then 1 else 0
  else Partial.probe j l z a b k

def factor (j : ℕ) (t : Layer K) (x a b i r : ℕ) : K :=
  ((List.range t.1.1).map fun k =>
    probe j t.2.1 t.2.2.1 t.2.2.2 x a b k * coreAt t.1 k i r).sum

def act (j : ℕ) (t : Layer K) (x : ℕ) (v : List K) (k : Key) :=
  ((List.range t.1.2.2.1).map fun r =>
    factor j t x k.1.1 k.1.2 k.2 r * read j t.1.2.2.1 v (k.1,r)).sum

def push (j : ℕ) (t : Layer K) (x : ℕ) (v : List K) :=
  (keys j t.1.2.1).map (act j t x v)

def generate (j : ℕ) (t : Layer K) (A : Rows K) :=
  (List.range t.1.1).flatMap fun x => A.map (push j t x)

noncomputable def step (j : ℕ) (t : Layer K) (A : Rows K) : Rows K :=
  RawBasis.select (generate j t A) (keys j t.1.2.1).length

noncomputable def sweep (j : ℕ) (guard : Rows K → Rows K) (l : List (Layer K)) :=
  l.foldr (fun t A => guard (step j t A)) [(keys j 1).map fun _ => 1]

def layers (u : Flat.Data K) (l r b : List ℕ) (z : FlatPivot.Raw K) : List (Layer K) :=
  (List.range u.length).map fun i =>
    (u.getD i default,(decide (i ∈ l),decide (i ∈ r)),decide (i ∈ b),z.getD i default)

theorem push_eq (G : Core K m p q) (l : Partial.Mode) (h : Bool) (z : Partial.Symbol K)
    (x : Fin m) (v : List K) :
    state j p (push j (Flat.block G,l,h,z) x.val v) =
      route G (fun a : Channel j => fun k => probe j l h z x.val a.1.val a.2.val k.val)
        (state j q v) := by
  funext y
  rw [push,show (Flat.block G).2.1 = p from rfl,tabulate,act,
    show (Flat.block G).2.2.1 = q from rfl,sum_range]
  simp only [factor,show (Flat.block G).1 = m from rfl,sum_range,key,core_value,route,
    LinearMap.coe_mk,AddHom.coe_mk]
  rfl

end TTOrder.FlatChannels
