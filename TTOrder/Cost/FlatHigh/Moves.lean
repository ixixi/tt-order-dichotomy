module

public import TTOrder.Cost.FlatHigh.Code

/-! A scan lists the axes of rank three in forward order, followed
by the remaining legal axes in reverse order. Ranks are recomputed
from the current cut instead of being stored with the moves. -/

@[expose] public section
namespace TTOrder.FlatHigh
open Queue FlatBook

variable {I : Type} [DecidableEq I] {v : View I} {rank : Finset I → ℕ} {r : Word → ℕ}

def names (v : View I) (xs : List (I × ℕ)) : Word := xs.map (fun p => v.name p.1)

theorem moves_key (h : ∀ S, r (v.key S) = min (rank S) 5) (G P : Finset I) :
    moves (ground v) r (v.key G) (v.key P) =
      names v ((High.scan G P v.order).run rank) := by
  let g := ground v
  have aux (l : List I) :
      (l.map v.name).filter (front g r (v.key G) (v.key P)) ++
        ((l.map v.name).filter (back g r (v.key G) (v.key P))).reverse =
      names v ((High.scan G P l).run rank) := by
    induction l with
    | nil => rfl
    | cons x l ih =>
      have hm : (decide (v.name x ∈ v.key G) && !decide (v.name x ∈ v.key P)) = true ↔
          x ∈ G \ P := by simp [v.mem]
      have hk : r (add g (v.name x) (v.key P)) = min (rank (insert x P)) 5 := by
        rw [add_key,h]
      rw [High.scan,List.map_cons,List.filter_cons,List.filter_cons]
      by_cases hx : x ∈ G \ P
      · rw [ite_eq_left hx,High.Query.run,High.Query.run_map]
        have hh := hm.mpr hx
        by_cases h3 : min (rank (insert x P)) 5 = 3
        · simp only [front,back,hh,hk,h3,decide_true,Bool.not_true,Bool.and_true,
            Bool.and_false,Bool.false_and,ite_true,Bool.false_eq_true,ite_false,
            List.cons_append,ih,High.place,names,List.map_cons]
        by_cases h4 : min (rank (insert x P)) 5 ≤ 4
        · simp only [front,back,hh,hk,h3,h4,decide_true,decide_false,Bool.not_false,
            Bool.and_true,Bool.and_false,ite_true,Bool.false_eq_true,ite_false,List.reverse_cons,
            ← List.append_assoc,ih,High.place,names,List.map_append,List.map_cons,List.map_nil]
        · simp only [front,back,hh,hk,h3,h4,decide_false,Bool.and_false,Bool.false_eq_true,
            ite_false,ih,High.place]
      · have hh := Bool.eq_false_iff.mpr (mt hm.mp hx)
        simp only [front,back,hh,Bool.false_and,Bool.false_eq_true,ite_false,hx,ih]
  exact aux v.order

theorem done_key (h : ∀ S, r (v.key S) = min (rank S) 5) (G P : Finset I) :
    done r (v.key G) (v.key P) = true ↔ P = G ∨ min (rank P) 5 = 3 := by
  simp [done,h,v.inj.eq_iff]

theorem tick_stop (r : Word → ℕ) (g G : Word) (s : State)
    (h : done r G s.2 = true ∨ moves g r G s.2 = []) (n : ℕ) :
    repeatStep (tick g r G) n s = s := by
  apply repeat_fixed
  simp only [tick,Bool.or_eq_true,decide_eq_true_eq,h,ite_true]

theorem tick_go (h : ∀ S, r (v.key S) = min (rank S) 5) {G P : Finset I}
    {x : I} {k : ℕ} {ys : List (I × ℕ)}
    (hn : ¬(P = G ∨ min (rank P) 5 = 3))
    (hm : (High.scan G P v.order).run rank = (x,k)::ys) (w : Word) :
    tick (ground v) r (v.key G) (w,v.key P) = (w ++ [v.name x],v.key (insert x P)) := by
  have hd := Bool.eq_false_iff.mpr (mt (done_key h G P).mp hn)
  simp [tick,hd,moves_key h,hm,names,add_key]

end TTOrder.FlatHigh
