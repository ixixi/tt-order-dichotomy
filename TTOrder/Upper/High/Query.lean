module

public import TTOrder.Upper.High.Rules

/-! Adaptive rank queries. A node reads one cut rank capped at five.
Only its selected continuation is evaluated or charged. -/

@[expose] public section
namespace TTOrder.High

inductive Query (I A : Type) where
  | done (value : A)
  | ask (cut : Finset I) (next : ℕ → Query I A)

namespace Query

variable {I A B : Type}

def bind (q : Query I A) (f : A → Query I B) : Query I B :=
  match q with
  | done x => f x
  | ask S k => ask S fun n => (k n).bind f

def map (q : Query I A) (f : A → B) : Query I B :=
  q.bind (fun x => done (f x))

def run (r : Finset I → ℕ) : Query I A → A
  | done x => x
  | ask S k => run r (k (min (r S) 5))

def tests (r : Finset I → ℕ) : Query I A → ℕ
  | done _ => 0
  | ask S k => tests r (k (min (r S) 5)) + 1

variable (r : Finset I → ℕ)

@[simp] theorem run_bind (q : Query I A) (f : A → Query I B) :
    (q.bind f).run r = (f (q.run r)).run r := by
  induction q with
  | done => rfl
  | ask S k ih => simp only [bind, run, ih]

@[simp] theorem tests_bind (q : Query I A) (f : A → Query I B) :
    (q.bind f).tests r = q.tests r + (f (q.run r)).tests r := by
  induction q with
  | done => simp [bind, run, tests]
  | ask S k ih => simp only [bind, tests, run, ih]; omega

@[simp] theorem run_map (q : Query I A) (f : A → B) :
    (q.map f).run r = f (q.run r) := by
  simp [map, run]

@[simp] theorem tests_map (q : Query I A) (f : A → B) :
    (q.map f).tests r = q.tests r := by
  simp [map, tests]

/-- Try the next candidate only after a failure. -/
def tryList (f : A → Query I (Option B)) : List A → Query I (Option B)
  | [] => done none
  | x :: xs => (f x).bind fun
      | none => tryList f xs
      | some y => done (some y)

variable {r} {f : A → Query I (Option B)} {xs : List A} {y : B}

theorem tryList_some (h : (tryList f xs).run r = some y) :
    ∃ x ∈ xs, (f x).run r = some y := by
  induction xs with
  | nil => contradiction
  | cons x xs ih =>
    rw [tryList, run_bind] at h
    cases he : (f x).run r with
    | none =>
      rw [he] at h
      obtain ⟨z, hz, hy⟩ := ih h
      exact ⟨z, List.mem_cons_of_mem _ hz, hy⟩
    | some v =>
      rw [he] at h
      exact ⟨x, List.mem_cons_self, he.trans h⟩

theorem tryList_none (h : (tryList f xs).run r = none) :
    ∀ x ∈ xs, (f x).run r = none := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [tryList, run_bind] at h
    cases he : (f x).run r with
    | none =>
      rw [he] at h
      intro a ha
      rcases List.mem_cons.mp ha with rfl | ha
      · exact he
      · exact ih h a ha
    | some v => rw [he] at h; contradiction

theorem tryList_tests {d : ℕ} (h : ∀ x, (f x).tests r ≤ d) :
    (tryList f xs).tests r ≤ xs.length * d := by
  induction xs with
  | nil => simp [tryList, tests]
  | cons x xs ih =>
    rw [tryList, tests_bind, List.length_cons, Nat.succ_mul]
    have := h x
    cases (f x).run r <;> simp only [tests] <;> omega

end Query
end TTOrder.High
