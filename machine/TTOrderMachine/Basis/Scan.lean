module
public import TTOrderMachine.Basis.Projection

/-! A column scan over arbitrary fields. The first step pads or truncates
each row to the requested column count. Each pivot operation projects
every row, including the pivot itself, without changing its length. -/

@[expose] public section
namespace TTOrder.RawBasis

variable {K : Type} [Field K] {n : ℕ}

def resize (n : ℕ) (v : List K) : List K :=
  (List.range n).map fun k => v.getD k 0

theorem vec_resize (n : ℕ) (v : List K) : vec n (resize n v) = vec n v := by
  funext i
  simp only [vec,resize,List.getD_eq_getElem?_getD,List.getElem?_map,List.getElem?_range i.isLt]
  rfl

theorem rank_resize (A : List (List K)) (n : ℕ) :
    (matrix (A.map (resize n)) n).rank = (matrix A n).rank := by
  have hi : image n (A.map (resize n)) = image n A := by
    ext v
    constructor
    · rintro ⟨w,hw,rfl⟩
      obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hw
      exact ⟨u,hu,(vec_resize n u).symm⟩
    · rintro ⟨u,hu,rfl⟩
      exact ⟨_,List.mem_map_of_mem hu,vec_resize n u⟩
  rw [rank_span,rank_span,hi]

def cancel (i : ℕ) (u v : List K) : List K :=
  (List.range v.length).map fun k => v.getD k 0 - (v.getD i 0 / u.getD i 0) * u.getD k 0

@[simp] theorem cancel_length (i : ℕ) (u v : List K) : (cancel i u v).length = v.length := by
  simp [cancel]

theorem cancel_get (i : ℕ) (u v : List K) {k : ℕ} (hk : k < v.length) :
    (cancel i u v).getD k 0 = v.getD k 0 - (v.getD i 0 / u.getD i 0) * u.getD k 0 := by
  simp only [cancel,List.getD_eq_getElem?_getD,List.getElem?_map,List.getElem?_range hk]
  rfl

theorem vec_cancel (i : Fin n) (u v : List K) (hv : v.length = n) :
    vec n (cancel i.val u v) = projection i (vec n u) (vec n v) := by
  funext k
  exact cancel_get _ _ _ (hv.symm ▸ k.isLt)

variable [DecidableEq K]

def pivot (i : ℕ) (A : List (List K)) : List K :=
  (A.filter fun v => !(decide (v.getD i 0 = 0))).getD 0 []

theorem pivot_mem (i : ℕ) (A : List (List K)) (h : (pivot i A).getD i 0 ≠ 0) :
    pivot i A ∈ A := by
  unfold pivot at *
  apply List.mem_of_mem_filter (p := fun v => !(decide (v.getD i 0 = 0)))
  cases he : A.filter (fun v => !(decide (v.getD i 0 = 0))) with
  | nil => exact (h (by rw [he,List.getD_nil,List.getD_nil])).elim
  | cons u l => exact List.mem_cons_self

theorem pivot_none (i : ℕ) (A : List (List K)) (h : (pivot i A).getD i 0 = 0) :
    ∀ v ∈ A, v.getD i 0 = 0 := by
  unfold pivot at h
  cases he : A.filter (fun v => !(decide (v.getD i 0 = 0))) with
  | nil => simpa using List.filter_eq_nil_iff.mp he
  | cons u l =>
    have hu : u ∈ A.filter (fun v => !(decide (v.getD i 0 = 0))) := by rw [he]; simp
    have hh := (List.mem_filter.mp hu).2
    rw [he,List.getD_cons_zero] at h
    rw [h] at hh
    simp at hh

abbrev State (K : Type) := ℕ × List (List K)

def pivotStep (t : State K) (i : ℕ) : State K :=
  let u := pivot i t.2
  if decide (u.getD i 0 = 0) then t else (t.1+1,t.2.map (cancel i u))

/-- Every column not on the remaining list has already been cleared. -/
def Covered (n : ℕ) (A : List (List K)) (l : List ℕ) : Prop :=
  ∀ k < n, k ∈ l ∨ ∀ v ∈ A, v.getD k 0 = 0

omit [DecidableEq K] in
private theorem covered_done {A : List (List K)} (h : Covered n A []) :
    (matrix A n).rank = 0 := by
  have h0 : Submodule.span K (image n A) = ⊥ := by
    rw [Submodule.span_eq_bot]
    rintro _ ⟨v,hv,rfl⟩
    funext k
    exact ((h k k.isLt).resolve_left List.not_mem_nil) v hv
  rw [rank_span,h0,finrank_bot]

private theorem scan (l : List ℕ) (t : State K) (hl : ∀ k ∈ l, k < n)
    (ht : ∀ v ∈ t.2, v.length = n) (hc : Covered n t.2 l) :
    (l.foldl pivotStep t).1 = t.1 + (matrix t.2 n).rank := by
  induction l generalizing t with
  | nil => rw [covered_done hc,Nat.add_zero]; rfl
  | cons i l ih =>
    have hi := hl i List.mem_cons_self
    have htail : ∀ k ∈ l, k < n := fun k hk => hl k (List.mem_cons_of_mem _ hk)
    rw [List.foldl_cons,pivotStep]
    dsimp only
    split
    · rename_i h
      apply ih t htail ht
      intro k hk
      rcases hc k hk with hh|hh
      · rcases List.mem_cons.mp hh with rfl|hm
        · exact .inr (pivot_none _ _ (of_decide_eq_true h))
        · exact .inl hm
      exact .inr hh
    · rename_i h
      have hn : (pivot i t.2).getD i 0 ≠ 0 := by simpa using h
      have hu := pivot_mem _ _ hn
      let u := pivot i t.2
      have hr : (matrix (t.2.map (cancel i u)) n).rank + 1 = (matrix t.2 n).rank :=
        rank_map t.2 ⟨i,hi⟩ hu hn (fun v hv => vec_cancel ⟨i,hi⟩ u v (ht v hv))
      have hw : ∀ w ∈ t.2.map (cancel i u), w.length = n := by
        intro w hw
        obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hw
        rw [cancel_length,ht v hv]
      have hz : Covered n (t.2.map (cancel i u)) l := by
        intro k hk
        by_cases hem : k ∈ l
        · exact .inl hem
        right
        intro w hmem
        obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hmem
        rw [cancel_get _ _ _ ((ht v hv).symm ▸ hk)]
        by_cases he : k = i
        · subst k
          rw [div_mul_cancel₀ _ hn,sub_self]
        have hm := (hc k hk).resolve_left (by simp [hem,he])
        rw [hm v hv,hm u hu,mul_zero,sub_self]
      rw [ih _ htail hw hz]
      dsimp only
      rw [← hr,Nat.add_assoc,Nat.add_comm 1]

theorem rank_scan (A : List (List K)) (n : ℕ) :
    ((List.range n).foldl pivotStep (0,A.map (resize n))).1 = (matrix A n).rank := by
  rw [scan (n := n) _ _ (fun _ h => List.mem_range.mp h) _ (fun k hk => .inl (List.mem_range.mpr hk))]
  · rw [Nat.zero_add,rank_resize]
  · intro v hv
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hv
    simp [resize]

end TTOrder.RawBasis
