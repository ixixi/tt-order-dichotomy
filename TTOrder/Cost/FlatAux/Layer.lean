module

public import TTOrder.Cost.FlatAux.Code

/-! Exact entries of the channel-diagonal layers and the endpoint
cores. This includes the summation over the initial channel index. -/

@[expose] public section
namespace TTOrder.FlatAux
open Auxiliary Product Encoding
open Local

variable {K F : Type} [Field K] [Field F] {d j m p q : ℕ} {n : Fin d → ℕ}
  {L R B : Finset (Fin d)} {z : FlatPivot.Raw K} {w : List (Fin d)}

def wts (j : ℕ) (L R B : Finset (Fin d)) (z : FlatPivot.Raw K) :
    Batch.Weights K n (j*j) :=
  fun c i x k => FlatChannels.probe j (Partial.flags L R i)
    (decide (i ∈ B) && !decide (x.val = 0)) (z.getD i.val default) (x.val-1)
    (finProdFinEquiv.symm c).1.val (finProdFinEquiv.symm c).2.val k.val

theorem layer_eq (j : ℕ) (L R B : Finset (Fin d)) (z : FlatPivot.Raw K)
    (i : Fin d) (G : Core K (n i) p q) :
    layer j (Flat.block G,Partial.flags L R i,decide (i ∈ B),z.getD i.val default) =
      Flat.block (Batch.layer (wts (n := n) j L R B z) i G) := by
  apply FlatBuild.make_eq (m := n i+1) (p := j*j*p) (q := j*j*q)
  intro x a b
  let u := finProdFinEquiv.symm a
  let v := finProdFinEquiv.symm b
  have he : (a.val / p = b.val / q) = (u.1 = v.1) :=
    by change (u.1.val = v.1.val) = _; exact propext Fin.val_inj
  have hc (k : Fin (n i)) : coreAt (Flat.block G) k.val (a.val % p) (b.val % q) = G k u.2 v.2 :=
    core_value G k u.2 v.2
  simp only [entry,show (Flat.block G).2.1 = p from rfl,
    show (Flat.block G).2.2.1 = q from rfl,decide_eq_true_eq,he,Batch.layer,Matrix.of_apply]
  split
  · simp only [FlatChannels.factor,adjust,show (Flat.block G).1 = n i from rfl,
      sum_range,hc,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul]
    rfl
  rfl

theorem ends_eq (j : ℕ) (O : Output K) (W : Batch.Weights K n (j*j)) :
    ends j O = Flat.data (Batch.tail W (endpoint j O) .nil) := by
  erw [ends,Batch.tail,Flat.data,Flat.data,Flat.data]
  congr 1
  · conv_lhs => arg 2; rw [← Nat.mul_one (j*j)]
    apply FlatBuild.make_eq
    intro u c v
    simp [endpoint,coef]
  congr 1
  apply FlatBuild.make_eq
  intro v u i
  simp [Matrix.of_apply,Fin.val_inj]

theorem close_eq (G : Core K m p q) :
    close (Flat.block G) = Flat.block (fun x =>
      (Matrix.of (fun _ _ => 1) : Matrix (Fin 1) (Fin p) K) * G x) := by
  unfold close
  change FlatBuild.make m 1 q (fun x _ b => ((List.range p).map fun a => Local.coreAt (Flat.block G) x a b).sum) = _
  apply FlatBuild.make_eq
  intro x i b
  simp only [sum_range,core_value,
    Matrix.mul_apply,Matrix.of_apply,one_mul]

theorem finish_eq {w : List (Axis (Fin d))} (C : Train K (size n) w p) (hw : w ≠ []) :
    finish (Flat.data C) = Flat.data (Batch.close C hw) := by
  cases C with
  | nil => contradiction
  | cons G C =>
    rw [finish,Flat.data,Batch.close,Flat.data,List.headD_cons,close_eq]
    rfl

theorem tail_eq (j : ℕ) (L R B : Finset (Fin d)) (z : FlatPivot.Raw K)
    (O : Output K) (C : Train K n w p) :
    (FlatChannels.path L R B z C).map (layer j) ++ ends j O =
      Flat.data (Batch.tail (wts j L R B z) (endpoint j O) C) := by
  induction C with
  | nil => exact ends_eq j O _
  | cons G C ih =>
    erw [FlatChannels.path,List.map_cons,List.cons_append,layer_eq,ih,Batch.tail,Flat.data]
    rfl

theorem build_eq (j : ℕ) (C : Train K n (List.finRange d) 1) (l r b : Queue.Word)
    (z : FlatPivot.Raw K) (O : Output K) :
    build j (Flat.data C) l r b z O =
      Flat.data (Batch.build (wts j (RawBasis.side d l) (RawBasis.side d r)
        (RawBasis.side d b) z) (endpoint j O) C) := by
  rw [build,FlatChannels.layers_eq,tail_eq,Batch.build,finish_eq _ (by simp [Batch.word])]

end TTOrder.FlatAux
