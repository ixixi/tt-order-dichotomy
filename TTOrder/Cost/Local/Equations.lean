module

public import TTOrder.Cost.Local.Limits

/-! The numerical tests use lists of natural numbers. These identities
relate each test to a single coordinate of the linear equations. -/

@[expose] public section
namespace TTOrder.Local

open Encoding Oracle
variable {j m p q : ℕ} {K : Type} [Field K]

theorem core_value (G : Core K m p q) (x : Fin m) (a : Fin p) (b : Fin q) :
    coreAt (Flat.block G) x.val a.val b.val = G x a b := by
  have e : (index x a b).val = (x.val*p+a.val)*q+b.val := by
    change b.val + q * (a.val + p * x.val) = _
    ac_rfl
  rw [coreAt,Flat.block]
  simp only [← e,List.getD_eq_getElem?_getD,entry_at,Option.getD_some]

theorem product_value (G : Core K m p q) (l : Bool) (z : Fin j → Fin m)
    (s : Perm j) (x : Fin j → Fin p) (y : Fin j → Fin q) :
    product (Flat.block G) l (key z) s (key x) (key y) =
      ∏ a, G (z (if l then s a else a)) (x a) (y a) := by
  rw [product,← List.prod_toFinset _ (List.nodup_finRange _),List.toFinset_finRange]
  cases l <;> simp only [Bool.false_eq_true,ite_false,ite_true,digit,core_value]

theorem rhs_value (G : Core K m p q) (l : Bool) (z : Fin j → Fin m)
    (B : Raw K j) (a : Fin B.1) (s : Perm j) (x : Fin j → Fin p) :
    rhs B (Flat.block G) l (key z) a.val s (key x) =
      move G l z ((readFrame q B).row a) (s,x) := by
  rw [rhs,show (Flat.block G).2.2.1 = q from rfl,sum_tuples]
  simp only [product_value,move,LinearMap.coe_mk,AddHom.coe_mk,readFrame]

theorem all_perms (f : Perm j → Bool) :
    (perms j).all f = true ↔ ∀ s, f s = true := by simp [perms]

theorem key_one (v : Fin j → Fin 1) : key v = List.replicate j 0 := by
  simp [key,Subsingleton.elim (α := Fin 1) (v _) 0,List.ofFn_const]

theorem signed_eq (A : Raw K j) (a : Fin A.1) :
    signed A a.val = readout K j ((readFrame 1 A).row a) := by
  rw [signed,perms,← List.sum_toFinset _ (Finset.nodup_toList _),Finset.toList_toFinset]
  simp only [readout,LinearMap.coe_mk,AddHom.coe_mk,readFrame,key_one]

variable [DecidableEq K]

theorem initial_iff (A : Raw K j) :
    initial A = true ↔ ∀ a, readout K j ((readFrame 1 A).row a) = 0 := by
  rw [initial,all_range]
  simp only [decide_eq_true_eq,signed_eq]
  rfl

theorem terminal_iff (A : Raw K j) :
    terminal A = true ↔ A.1 = 1 ∧ ∀ a, (readFrame 1 A).row a = 1 := by
  rw [terminal,Bool.and_eq_true,decide_eq_true_eq,all_perms]
  simp only [decide_eq_true_eq]
  refine and_congr_right fun h => ⟨fun he a => ?_,fun he s => ?_⟩
  · have ha : a.val = 0 := by have : a.val < A.1 := a.isLt; omega
    funext x
    simp only [readFrame,ha,key_one,he,Pi.one_apply]
  · have hu := congrFun (he ⟨0,h.symm ▸ Nat.zero_lt_one⟩) (s,fun _ => 0)
    simpa only [readFrame,key_one,Pi.one_apply] using hu

theorem transition_iff (A B : Raw K j) (G : Core K m p q) (l : Bool) :
    transition A B (Flat.block G) l = true ↔ A.1 ≤ j.factorial * p^j ∧
      ∀ (z : Fin j → Fin m) (a : Fin B.1),
        ∑ i : Fin A.1, coeff A (key z) a.val i.val • (readFrame p A).row i =
          move G l z ((readFrame q B).row a) := by
  simp only [transition,Bool.and_eq_true,decide_eq_true_eq,all_tuples,all_range,all_perms,
    show (Flat.block G).1 = m from rfl, show (Flat.block G).2.1 = p from rfl,rhs_value]
  refine and_congr_right fun _ => forall_congr' fun z => forall_congr' fun a => ?_
  rw [funext_iff]
  simp only [Prod.forall,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,lhs,sum_range]
  rfl

end TTOrder.Local
