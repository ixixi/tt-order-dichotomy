module

public import TTOrder.Cost.Queue.Strategy

/-! Select by inclusion of successful slots. The slot order is common
to all blocks. Interior certificates and their reversals are kept as
possible insertions. The table checks each proposal against all cuts. -/

@[expose] public section
namespace TTOrder.Queue
open Finset Search Repair Selection Product Module

abbrev Row := List Batch

def marks (a : Row) := a.map fun l => !decide (l = [])

def coversRow (a b : Row) := ((marks a).zip (marks b)).all fun p => !p.1 || p.2

def score (l : Batch) (a : Word → Row) (Z : Word) :=
  (l.filter fun B => coversRow (a B) (a Z)).length

def best (l : Batch) (a : Word → Row) :=
  l.filter fun Z => l.all fun B => decide (score l a B ≤ score l a Z)

def pool (a : Row) : Batch :=
  [] :: (a.flatten ++ a.flatten.map List.reverse)

def patch (w B : Word) (i : ℕ) (u v : Word) :=
  minus (w.take i) B ++ u ++ v ++ minus (w.drop i) B

def fill (l : Batch) (a : Word → Row) (Z w : Word) :=
  l.flatMap fun B => (List.range (w.length+1)).flatMap fun i =>
    (pool (a B)).flatMap fun u => (pool (a Z)).map (patch w B i u)

def restore (S : Word) (l : Batch) (a : Word → Row) : Instruction :=
  let Z := (best l a).getD 0 []
  ⟨[minus S Z],fill l a Z⟩

variable {I K : Type} [DecidableEq I] [Fintype I] [Field K] {n : I → ℕ}
  {v : View I} {T : Tensor K n} {J L R S H : Finset I} {k : ℕ} {m : Memo I}
  {F : Finset (Finset I)} {p : Pivot T (outer T L R S) Sᶜ (cutRank T S)}
  {A : Subalgebra K (Matrix (Fin (cutRank T S)) (Fin (cutRank T S)) K)}
  {hf : UniformFamily p.V (family T L R S) F A} {l : Batch} {a : Word → Row}
  {B Z : Finset I}

def Rated (v : View I) (hf : UniformFamily p.V (family T L R S) F A)
    (m : Memo I) (a : Word → Row) :=
  (∃ u : List (Kind K A), (∀ τ, τ ∈ u ↔ τ ∈ Prepare.labels A) ∧
    ∀ B ∈ F, marks (a (v.key B)) = u.map fun τ => (request hf m B τ).isSome) ∧
  (∀ B ∈ F, ∀ τ, Viable hf B τ → ∃ w, Internal hf B τ w ∧ w.map v.name ∈ pool (a (v.key B))) ∧
  ∀ B ∈ F, (pool (a (v.key B))).length ≤ if finrank K A = 2 then 7 else 5

omit [Fintype I] in
theorem Lists.mem_key (hl : Lists l v F) : v.key B ∈ l ↔ B ∈ F := by
  rw [← List.mem_toFinset,hl.2,mem_image]
  simp [v.inj.eq_iff]

omit [Fintype I] in
theorem Lists.decode (hl : Lists l v F) {y : Word} (hy : y ∈ l) :
    ∃ B ∈ F, v.key B = y :=
  mem_image.mp (by rw [← hl.2]; exact List.mem_toFinset.mpr hy)

theorem Rated.cmp (ha : Rated v hf m a) (hb : B ∈ F) (hz : Z ∈ F) :
    coversRow (a (v.key B)) (a (v.key Z)) = true ↔
      ∀ τ ∈ Prepare.labels A, (request hf m B τ).isSome → (request hf m Z τ).isSome := by
  obtain ⟨u,hu,he⟩ := ha.1
  rw [coversRow,he B hb,he Z hz]
  have hv (f g : Kind K A → Bool) :
      (u.map f).zip (u.map g) = u.map fun i => (f i,g i) := by
    clear he hu
    induction u with
    | nil => rfl
    | cons x u ih => simp [ih]
  rw [hv,List.all_eq_true]
  simp only [List.mem_map,forall_exists_index,and_imp,forall_apply_eq_imp_iff₂,hu]
  apply forall_congr'
  intro i
  cases (request hf m B i).isSome <;> simp

open scoped Classical in
theorem Rated.score_eq (ha : Rated v hf m a) (hl : Lists l v F) (hz : Z ∈ F) :
    score l a (v.key Z) = (below hf m (Prepare.labels A).toFinset Z).card := by
  have he : (l.filter fun B => coversRow (a B) (a (v.key Z))).toFinset =
      (below hf m (Prepare.labels A).toFinset Z).image v.key := by
    ext y
    rw [List.mem_toFinset,List.mem_filter,mem_image]
    by_cases hy : y ∈ l
    · obtain ⟨B,hb,rfl⟩ := hl.decode hy
      simp only [below,mem_filter,hy,true_and,ha.cmp hb hz,v.inj.eq_iff,
        exists_eq_right,hb,observed,Finset.subset_iff,List.mem_toFinset]
      grind
    · refine iff_of_false (fun h => hy h.1) ?_
      rintro ⟨B,hb,rfl⟩
      exact hy (hl.mem_key.mpr (mem_filter.mp hb).1)
  rw [score,← List.toFinset_card_of_nodup (hl.1.filter _),he,card_image_of_injective _ v.inj]

omit [Fintype I] in
theorem Lists.maximizer (hl : Lists l v F) (hne : F.Nonempty) (a : Word → Row) :
    ∃ Z ∈ F, (best l a).getD 0 [] = v.key Z ∧
      ∀ B ∈ F, score l a (v.key B) ≤ score l a (v.key Z) := by
  obtain ⟨Z,hz,hmax⟩ := F.exists_max_image (fun B => score l a (v.key B)) hne
  have hm : v.key Z ∈ best l a := by
    refine List.mem_filter.mpr ⟨hl.mem_key.mpr hz,List.all_eq_true.mpr ?_⟩
    intro y hy
    obtain ⟨B,hb,rfl⟩ := hl.decode hy
    exact decide_eq_true (hmax B hb)
  have h0 := List.length_pos_iff.mpr (List.ne_nil_of_mem hm)
  rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem h0,Option.getD_some]
  obtain ⟨hx,hh⟩ := List.mem_filter.mp (List.getElem_mem (l := best l a) h0)
  obtain ⟨Y,hy,he⟩ := hl.decode hx
  exact ⟨Y,hy,he.symm,fun B hb => he.symm ▸
    of_decide_eq_true (List.all_eq_true.mp hh _ (hl.mem_key.mpr hb))⟩

end TTOrder.Queue
