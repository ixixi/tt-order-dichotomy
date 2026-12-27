module

public import TTOrderMachine.TestOrder

/-! The permutation alone is a certificate. Framing d unary positions
numbered from zero costs exactly d squared bits. -/

@[expose] public section
namespace TTOrder.RawBasis

open Encoding Cslib.Encoding Cslib.Complexity Turing.MultiTapeTM
variable {K : Type} [Field K] [DecidableEq K] {c : Code K} {r : Reader c}
  {e : K ↪ Encoding.Bits} {b d : ℕ}

theorem position_length (p : List ℕ) (hp : p.Perm (List.range d)) :
    (encList encUnary p).length = d*d := by
  rw [Cslib.Encoding.length_encList,(hp.map _).sum_eq,hp.length_eq]
  clear hp
  induction d with
  | zero => simp
  | succ d ih =>
    simp only [List.range_succ,List.map_append,List.map_singleton,List.sum_append,
      List.sum_singleton,encUnary_apply,List.length_replicate,List.length_append,
      List.length_singleton,Nat.mul_add,Nat.add_mul,Nat.mul_one,Nat.one_mul]
    simp only [encUnary_apply,List.length_replicate] at ih
    omega

theorem Test.permutation (T : Test r b e) (hb : 1 ≤ b) :
    language r b ∈ NP encBits := by
  obtain ⟨f,hf,h⟩ := T.given_mem hb
  refine mem_NP_of_check (p := Polynomial.X * Polynomial.X) (Decoder.list Decoder.unary)
    hf ?_ ?_
  · intro s p hfp
    obtain ⟨u,hx,w,_,hw⟩ := (h (s,p)).mpr hfp
    exact ⟨u,hx,w,hw⟩
  · rintro s ⟨u,hx,w,hw⟩
    refine ⟨w.map Fin.val,(h _).mp ⟨u,hx,w,rfl,hw⟩,?_⟩
    rw [position_length _ ((Fixed.valid_iff _ _).mp (Fixed.valid_encode w hw.1 hw.2.1)),
      Polynomial.eval_mul,Polynomial.eval_X]
    have hd := (Input.read_bounds r hx).1
    exact Nat.mul_le_mul hd hd

theorem rational_permutation (hb : 1 ≤ b) : language ratReader b ∈ NP encBits :=
  (testQ b).permutation hb

theorem finite_permutation [Fintype K] (r : Reader c) (hb : 1 ≤ b) :
    language r b ∈ NP encBits := (testF r b).permutation hb

end TTOrder.RawBasis
