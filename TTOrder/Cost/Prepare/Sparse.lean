module

public import TTOrder.Cost.Prepare.Front
public import TTOrder.Cost.Program.Table

/-! Only the reached rows are used by the bottom-up evaluator.
Its entire adaptive query, including its cost on every oracle, is
unchanged when all other rows are left blank. -/

@[expose] public section
namespace TTOrder.Prepare
open Finset Search High

variable {I K A : Type} [DecidableEq I] {G J : Finset I} {a b : Rows I}
  {q : Plans I} {r : Answer I} {f : Front I}

theorem Accurate.reached_eq (h : Accurate q r G G.card f) (t : ℕ) (ht : t ≤ G.card) :
    reached f.data G t = reached (issued q r) G t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [reached,reached,ih (by omega)]
    congr 1
    apply biUnion_congr rfl
    intro S hS
    rw [h.data S (reached_mono _ _ (show t ≤ G.card by omega) hS)]

theorem fill_agree (u : Table I) (l : List (Finset I)) (he : ∀ S ∈ l, a S = b S) :
    Program.fill J a u l = Program.fill J b u l := by
  induction l with
  | nil => rfl
  | cons S l ih =>
    rw [Program.fill,Program.fill,he S List.mem_cons_self]
    simp only [ih (fun Y hy => he Y (List.mem_cons_of_mem _ hy))]


theorem Accurate.stages_eq (h : Accurate q r G G.card f) (t : ℕ) :
    Program.stages J G f.data t = Program.stages J G (issued q r) t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [Program.stages,Program.stages,ih]
    congr 1
    funext u
    rw [layer,layer,h.reached_eq G.card le_rfl]
    exact fill_agree _ _ (fun S hS => h.data S (mem_filter.mp (mem_toList.mp hS)).1)

theorem Accurate.evaluate_eq (h : Accurate q r G G.card f) :
    Program.evaluate J G f.data = Program.evaluate J G (issued q r) := by
  rw [Program.evaluate,Program.evaluate,h.stages_eq]

variable [Fintype I]

def relay : Query I A → Ask I A
  | .done x => .done x
  | .ask S k => .ask (code S Sᶜ) fun t => relay (k t)

variable [Field K] {n : I → ℕ} (T : Tensor K n)

theorem relay_run (p : Query I A) :
    (relay p).run (oracle T) = p.run (cutRank T) := by
  induction p with
  | done x => rfl
  | ask S k ih =>
    have he : min (oracle T (code S Sᶜ)) 5 = min (cutRank T S) 5 := cut_run T S
    rw [relay,Query.run,Query.run,he,ih]

theorem relay_tests (p : Query I A) :
    (relay p).tests (oracle T) = p.tests (cutRank T) := by
  induction p with
  | done x => rfl
  | ask S k ih =>
    have he : min (oracle T (code S Sᶜ)) 5 = min (cutRank T S) 5 := cut_run T S
    rw [relay,Query.tests,Query.tests,he,ih]

noncomputable def solve (q : Plans I) (w : List I) (J G : Finset I) :
    Ask I (Option (List I)) :=
  (front q w G G.card).bind fun u => relay (Program.evaluate J G u.data)

variable {T} {w : List I}

theorem solve_spec {c : ℕ} (h : Schedule (cutRank T) J G (issued q (oracle T)))
    (hc : ∀ S ∈ reached (issued q (oracle T)) G G.card,
      (children w S (issued q (oracle T) S)).toFinset = (issued q (oracle T) S).children)
    (hq : ∀ S ∈ reached (issued q (oracle T)) G G.card, (q S).tests (oracle T) ≤ c) :
    (solve q w J G).run (oracle T) = Search.run (cutRank T) J G (issued q (oracle T)) ∧
    (solve q w J G).tests (oracle T) ≤ (reached (issued q (oracle T)) G G.card).card *
      (c + Program.perRow (Fintype.card I)) := by
  obtain ⟨hf,ht⟩ := front_spec hc hq
  rw [solve,Query.run_bind,Query.tests_bind,hf.evaluate_eq,relay_run,relay_tests,
    Program.evaluate_eq,mul_add]
  exact ⟨rfl,Nat.add_le_add ht (Program.evaluate_cost h)⟩

end TTOrder.Prepare
