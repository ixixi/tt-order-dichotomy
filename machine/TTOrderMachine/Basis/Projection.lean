module
public import TTOrder.Cost.RawBasis

/-! One pivot projects the row span onto the hyperplane of rows whose
pivot coordinate vanishes. Its kernel in that span is exactly one line. -/

@[expose] public section
namespace TTOrder.RawBasis

variable {K : Type} [Field K] {n : ℕ}

def vec (n : ℕ) (v : List K) : Fin n → K := fun i => v.getD i.val 0

def image (n : ℕ) (A : List (List K)) : Set (Fin n → K) :=
  {v | ∃ l ∈ A, vec n l = v}

theorem row_image (A : List (List K)) (n : ℕ) :
    Set.range (matrix A n).row = image n A := by
  ext v
  constructor
  · rintro ⟨i,rfl⟩
    refine ⟨A[i.val],List.getElem_mem _,?_⟩
    funext k
    change A[i.val].getD k.val 0 = (A.getD i.val []).getD k.val 0
    rw [List.getD_eq_getElem?_getD (l := A),List.getElem?_eq_getElem i.isLt]
    rfl
  · rintro ⟨a,ha,rfl⟩
    obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp ha
    refine ⟨⟨i,hi⟩,?_⟩
    funext k
    change (A.getD i []).getD k.val 0 = A[i].getD k.val 0
    rw [List.getD_eq_getElem?_getD (l := A),List.getElem?_eq_getElem hi]
    rfl

theorem rank_span (A : List (List K)) (n : ℕ) :
    (matrix A n).rank = Module.finrank K (Submodule.span K (image n A)) := by
  rw [← Matrix.finrank_span_range_row,row_image]

def projection (i : Fin n) (u : Fin n → K) : (Fin n → K) →ₗ[K] (Fin n → K) where
  toFun v := v - (v i / u i) • u
  map_add' v w := by
    simp only [Pi.add_apply,add_div,add_smul]
    abel
  map_smul' a v := by
    simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply,smul_sub,smul_smul,mul_div_assoc]

theorem rank_drop (S : Submodule K (Fin n → K)) (i : Fin n) (u : Fin n → K)
    (hu : u ∈ S) (h : u i ≠ 0) :
    Module.finrank K (S.map (projection i u)) + 1 = Module.finrank K S := by
  let a : S := ⟨u,hu⟩
  have ha : a ≠ 0 := fun e => h (congrFun (congrArg Subtype.val e) i)
  have hz : projection i u u = 0 := by
    change u - (u i / u i) • u = 0
    rw [div_self h,one_smul,sub_self]
  have hk : LinearMap.ker ((projection i u).domRestrict S) = Submodule.span K {a} := by
    ext v
    rw [LinearMap.mem_ker,Submodule.mem_span_singleton]
    constructor
    · intro hv
      change v.val - (v.val i / u i) • u = 0 at hv
      exact ⟨v.val i / u i,Subtype.ext (sub_eq_zero.mp hv).symm⟩
    · rintro ⟨c,rfl⟩
      change projection i u (c • u) = 0
      rw [map_smul,hz,smul_zero]
  have ht := LinearMap.finrank_range_add_finrank_ker ((projection i u).domRestrict S)
  rwa [LinearMap.range_domRestrict,hk,finrank_span_singleton ha] at ht

theorem rank_map (A : List (List K)) (i : Fin n) {u : List K}
    (hu : u ∈ A) (h : vec n u i ≠ 0) {f : List K → List K}
    (hf : ∀ v ∈ A, vec n (f v) = projection i (vec n u) (vec n v)) :
    (matrix (A.map f) n).rank + 1 = (matrix A n).rank := by
  have hs : image n (A.map f) = projection i (vec n u) '' image n A := by
    ext w
    constructor
    · rintro ⟨l,hl,rfl⟩
      obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hl
      exact ⟨vec n v,⟨v,hv,rfl⟩,(hf v hv).symm⟩
    · rintro ⟨_,⟨v,hv,rfl⟩,rfl⟩
      exact ⟨f v,List.mem_map_of_mem hv,hf v hv⟩
  rw [rank_span,rank_span,hs,← Submodule.map_span]
  exact rank_drop _ i _ (Submodule.subset_span ⟨u,hu,rfl⟩) h

end TTOrder.RawBasis
