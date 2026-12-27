module

public import TTOrder.Upper.High.Query

/-! A high-interval solver. Each scan orders rank-three moves first.
A trial takes one prescribed move, then proceeds greedily through rank
four. A successful segment ends at rank three or at the target, and
the next phase never revisits the other trials in that segment. -/

@[expose] public section
namespace TTOrder.High

variable {I : Type} [DecidableEq I]

/-- Store the rank so the move never needs to be queried twice in one scan. -/
def place (x : I) (k : ℕ) (ys : List (I × ℕ)) :=
  if k = 3 then (x, k) :: ys else if k ≤ 4 then ys ++ [(x, k)] else ys

def scan (G P : Finset I) : List I → Query I (List (I × ℕ))
  | [] => .done []
  | x :: xs =>
    if x ∈ G \ P then
      .ask (insert x P) fun k => (scan G P xs).map (place x k)
    else scan G P xs

/-- Record the segment's axes and its final cut. -/
abbrev Segment (I : Type) := List I × Finset I

def prepend (x : I) (v : Option (Segment I)) : Option (Segment I) :=
  v.map fun s => (x :: s.1, s.2)

variable (axes : List I) (G : Finset I)

/-- Take the first good move whenever the current rank is four. The fuel
bounds the number of additional axes that may still be read. -/
def throughFour : ℕ → Finset I → ℕ → Query I (Option (Segment I))
  | 0, P, k => .done (if P = G ∨ k = 3 then some ([], P) else none)
  | n+1, P, k =>
    if P = G ∨ k = 3 then .done (some ([], P))
    else (scan G P axes).bind fun
      | [] => .done none
      | (x, t) :: _ => (throughFour n (insert x P) t).map (prepend x)

def trial (P : Finset I) (a : I × ℕ) : Query I (Option (Segment I)) :=
  (throughFour axes G (axes.length - 1) (insert a.1 P) a.2).map (prepend a.1)

def segment (P : Finset I) : Query I (Option (Segment I)) :=
  (scan G P axes).bind (Query.tryList (trial axes G P))

def phases : ℕ → Finset I → Query I (Option (List I))
  | 0, P => .done (if P = G then some [] else none)
  | n+1, P =>
    if P = G then .done (some [])
    else (segment axes G P).bind fun
      | none => .done none
      | some (w, Y) => (phases n Y).map (fun v => v.map (w ++ ·))

/-- Check the starting rank. Later cuts, including G, are checked when
entering them. The same test suffices for both endpoints if J = G. -/
def search (J : Finset I) : Query I (Option (List I)) :=
  if J ⊆ G then
    .ask J fun k => if k ≤ 4 then phases axes G axes.length J else .done none
  else .done none

variable {axes G} {r : Finset I → ℕ} {P : Finset I} {a : I × ℕ}

omit [DecidableEq I] in
private theorem mem_place (x : I) (k : ℕ) (ys : List (I × ℕ)) :
    a ∈ place x (min k 5) ys ↔ a ∈ ys ∨ (a = (x, k) ∧ k ≤ 4) := by
  by_cases hk : k ≤ 4
  · rw [Nat.min_eq_left (by omega : k ≤ 5)]
    by_cases he : k = 3 <;> simp [place, he, hk, or_comm]
  · simp [place, Nat.min_eq_right (by omega : 5 ≤ k), hk]

/-- Exact description of every retained move, including the cached rank. -/
theorem mem_scan :
    a ∈ (scan G P axes).run r ↔
      a.1 ∈ axes ∧ a.1 ∈ G \ P ∧ a.2 = r (insert a.1 P) ∧ a.2 ≤ 4 := by
  induction axes with
  | nil => simp [scan, Query.run]
  | cons x xs ih =>
    by_cases hx : x ∈ G \ P
    · rw [scan, ite_eq_left hx, Query.run, Query.run_map, mem_place, ih, List.mem_cons]
      constructor
      · rintro (⟨ha, hm, ht⟩ | ⟨rfl, hk⟩)
        · exact ⟨.inr ha, hm, ht⟩
        · exact ⟨.inl rfl, hx, rfl, hk⟩
      · rintro ⟨ha, hm, he, hk⟩
        rcases ha with ha | ha
        · exact .inr ⟨Prod.ext ha (by simpa [ha] using he), by simpa only [he, ha] using hk⟩
        · exact .inl ⟨ha, hm, he, hk⟩
    · rw [scan, ite_eq_right hx, ih, List.mem_cons]
      constructor
      · exact fun ⟨ha, ht⟩ => ⟨.inr ha, ht⟩
      · exact fun ⟨ha, hm, ht⟩ => ⟨ha.resolve_left (fun he => hx (he ▸ hm)), hm, ht⟩

end TTOrder.High
