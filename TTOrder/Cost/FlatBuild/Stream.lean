module

public import TTOrder.Cost.FlatBuild.Basic

/-! The independent core computations agree with a traversal that
remembers the prefix and appends one axis at a time. -/

@[expose] public section
namespace TTOrder.FlatBuild

variable {K : Type} [Field K]
  (eval : Value K) (find : Finder) (b : ℕ) (dims : Path) (zero : Bool)

def left (f : Finder) (l : Path) : Mark :=
  if decide (l.length = 0) then (1,[]) else f l

def blockAt (l : Path) (i : ℕ) (last : Bool) : Flat.Block K :=
  let m := dims.getD i 0
  if zero then make m 1 1 (fun _ _ _ => 0)
  else
    let L := left find l
    let R := if last then (1,[]) else find (l ++ [i])
    make m L.1 R.1 (component eval b dims.length l i L R last)

def stream (l : Path) : Path → Flat.Data K
  | [] => []
  | i::v => blockAt eval find b dims zero l i (decide (v = [])) ::
    stream (l ++ [i]) v

theorem eq_stream (l v : Path) :
    (List.range' l.length v.length).map (core eval find b dims (l ++ v) zero) =
      stream eval find b dims zero l v := by
  induction v generalizing l with
  | nil => simp [stream]
  | cons i v ih =>
    rw [List.length_cons,List.range'_succ,List.map_cons,stream]
    congr 1
    · have e : decide (l.length + 1 = (l ++ i :: v).length) = decide (v = []) := by
        cases v <;> simp
      have h : (l ++ i::v).getD l.length 0 = i := by simp [List.getD_eq_getElem?_getD]
      simp only [core,e,h,List.take_left,blockAt,left]
    · simpa [List.append_assoc] using ih (l ++ [i])

theorem run_eq (v : Path) :
    run eval find b dims v =
      stream eval find b dims (decide ((find []).1 = 0)) [] v := by
  simpa [run,List.range_eq_range'] using eq_stream eval find b dims (decide ((find []).1 = 0)) [] v

end TTOrder.FlatBuild
