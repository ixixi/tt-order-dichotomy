module

public import TTOrder.Cost.Recover.Height

/-! On an encoded train the fallback coordinates are the first
physical values. The decoder reads the result in the new axis order. -/

@[expose] public section
namespace TTOrder.Recover
open Encoding

variable {K : Type} [Field K] [DecidableEq K] {c : Code K} {X : Input K} {s : Bits}
  {v : List (Fin X.d)} {b N d D W M : ℕ}

def origin (X : Input K) : Coord X.n := fun i => ⟨0,X.positive i⟩

def compute (X : Input K) (b : ℕ) (v : List (Fin X.d)) : Train K X.n v 1 × ℕ :=
  if h : v = [] then (Train.zeros v,0)
  else recover (origin X) X.train b v h

theorem sweeps_mono (h : d ≤ N) (j : ℕ) :
    SweepWork.totalOps j d D W 1 ≤ SweepWork.totalOps j N D W 1 :=
  Nat.add_le_add_right (Nat.mul_le_mul_right _ h) _

theorem cap_mono (h : d ≤ N) (b : ℕ) :
    SweepWork.capOps d D W b ≤ SweepWork.capOps N D W b := by
  induction b with
  | zero => exact le_rfl
  | succ b ih => exact Nat.add_le_add (sweeps_mono h _) ih

theorem total_mono (h : d ≤ N) :
    totalOps d D W b ≤ totalOps N D W b := by
  have hp : Point.ops d W ≤ Point.ops N W := Nat.mul_le_mul_right _ h
  have hs : searchOps d D W b ≤ searchOps N D W b :=
    Nat.add_le_add (cap_mono h b) (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ h))
  exact Nat.add_le_add (sweeps_mono h _) (Nat.mul_le_mul h
    (Nat.add_le_add (Nat.add_le_add hs (layerOps_mono le_rfl le_rfl le_rfl hp))
      (Nat.mul_le_mul_left _ hp)))

def Output (r : Reader c) (X : Input K) (v : List (Fin X.d)) (b N M : ℕ) : Prop :=
  let out := compute X b v
  let U := out.1
  U.eval = X.eval ∧ U.Bounded b ∧
    (∀ t ≤ v.length, U.bond t = max 1 (cutRank X.eval (v.take t).toFinset)) ∧
    out.2 ≤ totalOps N N N b ∧
    (∀ x ∈ coefficients U, (c.put x).length ≤ M) ∧
    (encode c U).length ≤ Height.outputBits N b M ∧
    ∃ Y : Input K, ∃ f : Fin Y.d ≃ Fin X.d, ∃ he : ∀ j, Y.n j = X.n (f j),
      (List.finRange Y.d).map f = v ∧ Input.decode r (encode c U) = some Y ∧
      (∀ t, Y.train.bond t = U.bond t) ∧
      ∀ x : Coord X.n, Y.eval (reindex f he x) = X.eval x

theorem on_bits (r : Reader c) (h : Input.decode r s = some X)
    (hb : 1 ≤ b) (hf : Fits X.eval b v)
    (he : ∀ x, (c.put (X.eval x)).length ≤ M)
    (hc : ∀ S (F : Frame X.n), F.r ≤ b → (F.matrix S X.eval).det ≠ 0 →
      ∀ l k, (c.put (coords F S X.eval l k)).length ≤ M) :
    Output r X v b s.length M := by
  obtain ⟨hN,hD,_,hW,_⟩ := Input.read_bounds r h
  have hn := List.nodup_finRange X.d
  have hw := List.toFinset_finRange X.d
  have hv := Height.order_ne_nil hf
  let U := (recover (origin X) X.train b v hv).1
  obtain ⟨he',hb',hr,hm⟩ := correct (origin X) X.train hn hw hb hv hf
    (P := fun x => (c.put x).length ≤ M) he hc
  have ho := (recovers_cost (origin X) X.train hn hw hb (fun i hi => (hW i hi).2)
    hD hv hf).2.2.2
  obtain ⟨Y,f,hf',hv',hy,ht,ht'⟩ := decode_order r U hv hf.1 hf.2.1
    X.positive (fun t ht => (hb' t ht).1)
  simp only [Output,compute,dite_eq_right hv]
  exact ⟨he',hb',hr,ho.trans (total_mono (List.length_finRange.trans_le hN)),hm,
    Height.encode_output r h (Height.order_perm hf) U hb' hm,Y,f,hf',hv',hy,ht,
    fun x => (ht' x).trans (congrFun he' x)⟩

theorem finite (l : List K) (hl : ∀ x, x ∈ l)
    (h : Input.decode (fixedReader l hl) s = some X) (hb : 1 ≤ b)
    (hf : Fits X.eval b v) :
    Output (fixedReader l hl) X v b s.length l.length :=
  on_bits _ h hb hf (fun _ => (fixed_length l hl _).le)
    (fun _ _ _ _ _ _ => (fixed_length l hl _).le)

end TTOrder.Recover
