module

public import TTOrderMachine.Characters.Roots
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Pi
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain

/-! The matrix order is fixed. Entries are framed independently
and may have unbounded bit length. -/

@[expose] public section
namespace TTOrder.Characters

open Cslib.Encoding Turing.MultiTapeTM ComputableInPolyTime

variable {K X : Type} {j : ℕ} {d : X ↪ List Bool} {e : K ↪ List Bool}

noncomputable def encMat (j : ℕ) (e : K ↪ List Bool) : Mat K j ↪ List Bool :=
  Matrix.of.symm.toEmbedding.trans (encPi (encPi e))

noncomputable abbrev encChoice (j : ℕ) (e : K ↪ List Bool) :=
  encProd (encMat j e) (encFinite (Site j))

noncomputable abbrev encRecord (j : ℕ) (e : K ↪ List Bool) :=
  encProd (encChoice j e) e

variable {M N : X → Mat K j} {p : X → Site j}

theorem entry_time {a b : X → Fin j} (hm : ComputableInPolyTime M d (encMat j e))
    (ha : ComputableInPolyTime a d (encFinite (Fin j)))
    (hb : ComputableInPolyTime b d (encFinite (Fin j))) :
    ComputableInPolyTime (fun x => M x (a x) (b x)) d e := by
  have hf : ComputableInPolyTime (fun x i k => M x i k) d (encPi (encPi e)) :=
    hm.of_enc_eq fun _ => rfl
  exact pi_apply' (pi_apply' hf ha) hb

theorem mat_time (h : ∀ i k, ComputableInPolyTime (fun x => M x i k) d e) :
    ComputableInPolyTime M d (encMat j e) := by
  have hf : ComputableInPolyTime (fun x i k => M x i k) d (encPi (encPi e)) :=
    pi fun i => pi (h i)
  exact hf.of_enc_eq fun _ => rfl

theorem site_time (hp : ComputableInPolyTime p d (encFinite (Site j))) (f : Site j → Fin j) :
    ComputableInPolyTime (fun x => f (p x)) d (encFinite (Fin j)) :=
  (of_finite f).comp hp

theorem diag_time (hp : ComputableInPolyTime p d (encFinite (Site j)))
    (hm : ComputableInPolyTime M d (encMat j e)) :
    ComputableInPolyTime (fun x => M x (p x).1 (p x).1) d e :=
  entry_time hm (site_time hp Prod.fst) (site_time hp Prod.fst)

variable [Field K]

theorem mul_time (op : Arithmetic e) (hm : ComputableInPolyTime M d (encMat j e))
    (hn : ComputableInPolyTime N d (encMat j e)) :
    ComputableInPolyTime (fun x => M x * N x) d (encMat j e) := by
  apply mat_time
  intro i k
  have h := mapConst (Finset.univ : Finset (Fin j)).toList
    (f := fun x r => M x i r * N x r k)
    (fun r _ => op.mul.comp ((entry_time hm (const i) (const r)).prod
      (entry_time hn (const r) (const k))))
  simp only [Matrix.mul_apply]
  simpa only [Function.comp_def,← List.sum_toFinset _ (Finset.nodup_toList _),
    Finset.toList_toFinset] using op.sum.comp h

theorem delta_time (op : Arithmetic e) (hp : ComputableInPolyTime p d (encFinite (Site j)))
    (hm : ComputableInPolyTime M d (encMat j e)) :
    ComputableInPolyTime (fun x => delta (p x) (M x)) d e := by
  have he := entry_time hm (site_time hp (fun a => a.2.1)) (site_time hp (fun a => a.2.2))
  have hc : ComputableInPolyTime (fun x => (1 : Mat K j) (p x).2.1 (p x).2.2) d e :=
    (of_finite (fun a : Site j => (1 : Mat K j) a.2.1 a.2.2)).comp hp
  exact op.sub.comp (he.prod (op.mul.comp (hc.prod (diag_time hp hm))))

theorem coord_time (op : Arithmetic e) (hp : ComputableInPolyTime p d (encFinite (Site j)))
    (hm : ComputableInPolyTime M d (encMat j e))
    (hn : ComputableInPolyTime N d (encMat j e)) :
    ComputableInPolyTime (fun x => coord (p x) (M x) (N x)) d (encProd e e) := by
  have hv := op.div.comp ((delta_time op hp hn).prod (delta_time op hp hm))
  have hu := op.sub.comp ((diag_time hp hn).prod (op.mul.comp (hv.prod (diag_time hp hm))))
  exact hu.prod hv

theorem poly_time (op : Arithmetic e) (hp : ComputableInPolyTime p d (encFinite (Site j)))
    (hm : ComputableInPolyTime M d (encMat j e)) :
    ComputableInPolyTime (fun x => poly (p x) (M x)) d (encProd e e) :=
  coord_time op hp hm (mul_time op hm hm)

theorem read_time (op : Arithmetic e) (j : ℕ) :
    ComputableInPolyTime (fun a : Record K j × Mat K j => read a.1 a.2)
      (encProd (encRecord j e) (encMat j e)) e := by
  have h := fst (encRecord j e) (encMat j e)
  have hc := coord_time op (snd' (fst' h)) (fst' (fst' h)) (snd (encRecord j e) (encMat j e))
  exact op.add.comp ((fst' hc).prod (op.mul.comp ((snd' hc).prod (snd' h))))

end TTOrder.Characters
