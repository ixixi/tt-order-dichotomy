module

public import TTOrder.Cost.Auxiliary
public import TTOrder.Cost.FlatBuild.Lookup
public import TTOrder.Cost.FlatChannels.Extract
public import TTOrder.Cost.FlatHigh
public import TTOrder.Cost.Six

/-! Raw construction of the auxiliary train. The endpoint matrices
are stored by channel, each with nine row-major entries. Their linear
extension is required to agree only on the generated algebra. -/

@[expose] public section
namespace TTOrder.FlatAux
open Auxiliary Product Encoding

variable {K F : Type} [Field K] [Field F] {d j m p q : ℕ} {n : Fin d → ℕ}
  {L R B : Finset (Fin d)} {z : FlatPivot.Raw K} {w : List (Fin d)}

abbrev Output (K : Type) := List (List K)

def coef (O : Output K) (a u v : ℕ) := (O.getD a []).getD (u*3+v) 0

def endpoint (j : ℕ) (O : Output K) (c : Fin (j*j)) : Mat K :=
  Matrix.of fun u v => coef O c.val u.val v.val

def Realizes (φ : K →+* F) (O : Output K) {T : Tensor F n} (P : Pivot T L R j)
    {A : Subalgebra F (Matrix (Fin j) (Fin j) F)} (t : Three F A) : Prop :=
  ∃ W : A → Mat F, W 1 = 1 ∧
    (∀ (U V : Type) [Fintype U] [Fintype V] (f : U → V → A),
      (Frozen.blocks fun u v => W (f u v)).rank =
        (Frozen.blocks fun u v => t.matrix (f u v)).rank) ∧
  ∃ H : Matrix (Fin j) (Fin j) F →ₗ[F] Mat F,
    (∀ a : A, H (a.val * P.minor) = W a) ∧
    ∀ (c : Fin (j*j)) (u v : Fin 3), φ (coef O c.val u.val v.val) =
      H (Matrix.single (finProdFinEquiv.symm c).1 (finProdFinEquiv.symm c).2 1) u v

def adjust (t : FlatChannels.Layer K) (x : ℕ) : FlatChannels.Layer K :=
  (t.1,t.2.1,t.2.2.1 && !decide (x = 0),t.2.2.2)

def entry (j : ℕ) (t : FlatChannels.Layer K) (x a b : ℕ) : K :=
  let p := t.1.2.1
  let q := t.1.2.2.1
  let c := a / p
  if decide (c = b / q) then
    FlatChannels.factor j (adjust t x) (x-1) (c/j) (c%j) (a%p) (b%q)
  else 0

def layer (j : ℕ) (t : FlatChannels.Layer K) : Flat.Block K :=
  FlatBuild.make (t.1.1+1) (j*j*t.1.2.1) (j*j*t.1.2.2.1) (entry j t)

def ends (j : ℕ) (O : Output K) : Flat.Data K :=
  [FlatBuild.make 3 (j*j) 3 (fun u c v => coef O c u v),
   FlatBuild.make 3 3 1 (fun v u _ => if decide (u = v) then 1 else 0)]

def close (t : Flat.Block K) : Flat.Block K :=
  FlatBuild.make t.1 1 t.2.2.1 (fun x _ b =>
    ((List.range t.2.1).map fun a => Local.coreAt t x a b).sum)

def finish (l : Flat.Data K) : Flat.Data K := close (l.headD default) :: l.drop 1

def build (j : ℕ) (u : Flat.Data K) (l r b : Queue.Word) (z : FlatPivot.Raw K)
    (O : Output K) : Flat.Data K :=
  finish ((FlatChannels.layers u l r b z).map (layer j) ++ ends j O)

end TTOrder.FlatAux
